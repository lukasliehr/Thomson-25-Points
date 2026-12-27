"""Single-CPU workers for independent compression and fresh search jobs.

Run 'plan' once, then start 'run' separately on each chosen processor.
Each worker claims an exclusive advisory lock per job. A stopped worker
leaves its unfinished job eligible for the next invocation.
"""
import argparse
import contextlib
import fcntl
import heapq
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import math
import numpy as np
import time
from tempfile import TemporaryDirectory

from bench import ROOT, build
from seed import source_box,read_shape,lens_shape,materialize,mean_start
from bridge.angfast.fold import three
from bridge.angfast.cutoffs import values,PROVED
from packet import packet, references, require, words
from archive import dump,compress,root_domain,slots,rows,measure,positive,write_archive,replay,map_box
from subtree import box
from bridge.angfast.check import fast_build


def atomic(path,blob):
    tmp=path.with_name(path.name+f'.tmp-{os.getpid()}')
    tmp.write_bytes(blob)
    tmp.replace(path)


def count(shape):
    if not isinstance(shape,list):return (1,0) if shape else (0,1)
    return tuple(map(sum,zip(*(count(x) for x in shape[2:]))))


def paired(work,shape,domain,levels):
    """Repartition the whole 59 domain before numerical search."""
    cuts=[(29,860),(56,850),(35,900),(5,880),(54,850),(67,840),(41,850),(51,880)]
    require(1<=levels<=len(cuts))
    samples=[]
    def collect(branch,key,b):
        if branch is None:
            samples.append((b,np.fromfile(work/'seeds'/(key+'.raw'))))
            return
        e,t,l,r=branch
        collect(l,key+'0',box(b,e,t,0))
        collect(r,key+'1',box(b,e,t,1))
    collect(shape,'59_',domain)
    def start(key,b,depth):
        if depth<levels:
            e,t=cuts[depth]
            return [e,t,*[start(k,a,levels if k.endswith('01') else depth+1)
                          for k,a in three(key,b,e,t)]]
        def overlaps(x):
            return all(b[i]<x[i+1] and x[i]<b[i+1] for i in range(0,138,2))
        starts=[y for x,y in samples if overlaps(x)]
        require(starts,'no warm start')
        sub=np.linspace(0,len(starts)-1,min(12,len(starts)),dtype=int)
        mean_start([starts[i] for i in sub]).tofile(work/'seeds'/(key+'.raw'))
        return None
    return start('59_',domain,0)


def compile_tools(work,mobile=False,support=False,feedback=False):
    # Every child process inherits the caller's affinity and scheduling policy.
    flags=(['-DANG_TRAIN'] if mobile else [])+(['-DN25_SUPPORT'] if support else [])
    if feedback:flags.append('-DN25_SAMPLES')
    build(work,diag=True,source='warm.cpp',name='solver',extra=flags)
    fast_build(work,support)
    if feedback:fast_build(work,support,samples=True)


def plan(a):
    work=a.work.resolve()
    require(1<=a.group<=512 and 1<=a.depth<=8,'invalid group or depth')
    work.mkdir(parents=True,exist_ok=True)
    require(not any(work.iterdir()),'a new or empty work directory is required')
    for key in ('jobs','locks','done','seeds','logs','tmp'):(work/key).mkdir()
    lab,suffix=a.node.split('_')
    label=int(lab)
    require(lab==str(label) and label in words() and set(suffix)<=set('01'))
    source=a.source.resolve() if a.source else None
    require(not (source and a.lens),'choose source or lens')
    require(not (source and a.short),'use a fresh plan for short edges')
    require(not a.paired or (a.lens and a.node=='59_'),'paired splits need the whole 59 lens')
    thresholds=values(json.loads(a.cutoffs.read_text()) if a.cutoffs else PROVED)
    if a.lens:
        shape,anc=lens_shape(work,a.node,a.lens_depth)
        domain=map_box(label,a.short)
        for e,t,bit in anc:domain=box(domain,e,t,bit)
        if a.paired:shape=paired(work,shape,domain,a.paired)
    elif source:
        domain,anc=source_box(source,a.node)
        shape=read_shape(source,a.node,allow_open=a.allow_open)
    else:
        require(not suffix,'a fresh search starts at the whole map')
        domain,anc=map_box(label,a.short),[]
        shape=None
        from bridge.stress import prepare
        prepare.search.set_limits(True)
        with TemporaryDirectory(dir=work/'tmp')as d:
            raw=prepare.setup(Path(d),str(label))
            shutil.copyfile(str(raw)+'.start',work/'seeds'/(a.node+'.raw'))
    jobs={}
    def group(sh,key,b):
        n,j=count(sh)
        if (j==0 and n<=a.group) or sh is None:
            jobs[key]=dict(key=key,box=b,shape=sh,count=n)
            return key
        if len(sh)==5:
            return [*sh[:2],*[group(child,k,z)for child,(k,z)in zip(sh[2:],three(key,b,*sh[:2]),strict=True)]]
        e,t,l,r=sh
        return [e,t,group(l,key+'0',box(b,e,t,0)),group(r,key+'1',box(b,e,t,1))]
    spine=group(shape,a.node,domain)
    n,m=count(shape)
    data=dict(map=label,node=a.node,source=str(source) if source else None,ancestors=anc,spine=spine,
              depth=a.depth,mobile=a.mobile,references=references(label),before=n,open=m,cutoffs=thresholds,lens=a.lens,
              short=a.short,support=a.support,paired=a.paired,feedback=a.feedback)
    for key,spec in jobs.items():
        atomic(work/'jobs'/(key+'.json'),dump(spec))
        if spec['shape'] is None and source:
            shutil.copyfile(source/(key+'.raw'),work/'seeds'/(key+'.raw'))
    atomic(work/'plan.json',dump(data))
    print('planned',a.node,'closed source leaves',n,'fresh branches',m,'initial jobs',len(jobs),flush=True)
    if not a.no_build:compile_tools(work,a.mobile,a.support,a.feedback)


def enumerate_jobs(work,head):
    """Only children of committed jobs become visible. Metadata are tiny."""
    root,b=root_domain(head)
    def expand(key):
        p=work/'done'/(key+'.json')
        if not p.exists():
            yield key,None
        else:
            info=json.loads(p.read_bytes())
            yield key,info
            for v in info['children']:yield from expand(v)
    for key,_,_ in slots(head['spine'],root,b):yield from expand(key)


@contextlib.contextmanager
def lock(work,key):
    with (work/'locks'/key).open('a') as f:
        try:fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
        except BlockingIOError:yield False
        else:yield not (work/'done'/(key+'.json')).exists()


def status(work,head):
    alljobs=list(enumerate_jobs(work,head))
    ready=[info for k,info in alljobs if info is not None]
    todo=[k for k,info in alljobs if info is None]
    print(head['node'],'source',head['before'],'open source',head['open'],'done',len(ready),'pending',len(todo),
          'checked leaves',sum(a['leaves'] for a in ready),'ready bytes',sum(a['bytes'] for a in ready),
          'wall seconds summed over jobs',round(sum(a['elapsed']for a in ready),2),flush=True)
    if todo:print('pending examples',*todo[:6],flush=True)
    return todo


def settings(fresh,maxdepth,mobile,repair=False,whole=False):
    common=dict(BASE=15, BASEPROX=.02, BASESIG=2.e-5, BASESTEPS=130,
                ADJUST=1, ROUND2=13, STEP2=165, ROOT=46, ROOTSTEPS=190, EXTRA=8,
                POLISH=.0015, MIX=.33, DIAGMIX=.12, REG=.000052, PROX=.0002,
                GOAL=.00085, DEG=2, DIAGCOUNT=8)
    if fresh:common.update(ROOT=34,BASE=12)
    if whole:common.update(BASE=36,BASEPROX=.03,BASESIG=5.e-5,BASESTEPS=150)
    env={**{k:str(v)for k,v in common.items()},**os.environ}
    if repair:
        env.update(ROOT='72',ROOTSTEPS='180',GOAL='.002',BASE='30',
                   BASEPROX='.06',BASESIG='6e-5',BASESTEPS='120',PROX='.0006')
    env.update(FRESH=str(int(fresh)),CAP='1500',MAXDEPTH=str(maxdepth if fresh else 130))
    return env


def shrink(d):
    """Keep the original integer vectors. The shared fields live in the header."""
    for k in ('box','map','references'):del d[k]
    if not any(any(row) for row in d['diagonals']):del d['diagonals']
    if not d['angular']:del d['knots'],d['angular']
    return d


def build_job(work,head,spec,opts):
    key=spec['key']; begin=time.monotonic()
    shape=spec['shape']
    fresh=shape is None
    domain=spec['box']
    source=Path(head['source']) if head['source'] else None
    seed=work/'seeds'/(key+'.raw') if fresh else None
    with TemporaryDirectory(dir=work/'tmp',prefix=key+'.')as d:
        path=Path(d)/key
        materialize(path,source,key,domain,shape,nstarts=opts.starts,seed=seed,cutoffs=head.get("cutoffs"))
        hints=Path(str(path)+'.peaks')
        inherited=work/'seeds'/(key+'.peaks')
        if inherited.is_file():shutil.copyfile(inherited,hints)
        old=Path(str(path)+'.tree')
        logfile=work/'logs'/(key+'.log')
        def build_stage(tag,repair=False):
            env=settings(fresh,head['depth'],head['mobile'],repair=repair,whole=not head['source'] and key==head['node'])
            if tag=='retry':env.update(FORCE_SPLIT='1',GOAL='.0032',BASE='22',RADIUS='1')
            with logfile.open('a') as log:
                trial=subprocess.run([work/'solver',path,tag],env=env,stdout=log)
                if trial.returncode in (-6,-8):
                    print('discarded numerical fit',key,tag,trial.returncode,flush=True)
                    return None
                trial.check_returncode()
            return Path(str(path)+'.'+tag)
        def submit(folder,default=False):
            if default:folder=old
            if folder is None:return None
            pending={};origins={};invalid=set()
            def load(rel):
                addr=key+rel[1:]
                new=folder/(rel+'.node')
                baseline=default or not new.is_file()
                words=(old/(rel+'.node') if baseline else new).read_text().split()
                if words[0]=='S':return [int(words[1]),int(words[2]),load(rel+'0'),load(rel+'1')]
                if words[0]=='B' and fresh:
                    pending[addr]=folder/(rel+'.seed')
                    return addr
                src=old if baseline or words[0]=='B' else folder
                try:
                    if src!=old:
                        # Fine::rescore returns 100 on an empty set of sampled
                        # maxima. Such a return is not an interval exclusion.
                        score=float(words[1])
                        require(math.isfinite(score) and abs(score)<10,'unusable fitted score')
                    data=packet(path,src/rel,head['map'],opts.eps)
                except (ArithmeticError,ValueError,IndexError) as error:
                    print('discarded proposal',addr,str(error),flush=True)
                    invalid.add(addr)
                    pending[addr]=Path(str(path)+'.start')
                    return addr
                origins[addr]=src/(rel+'.raw')
                return shrink(data)
            member=dict(key=key,root=load('r'))
            if type(member['root'])is str:return None
            entries,_=rows(head,member,key,domain)
            values=measure(work/'combined',entries)
            failed={k for k,m in values.items() if not positive(m)}
            if failed and (work/'samples').is_file():
                for addr,packet_text in entries:
                    if addr not in failed:continue
                    dest=hints if addr==key else work/'seeds'/(addr+'.peaks')
                    subprocess.run([work/'samples'],input=packet_text,text=True,capture_output=True,
                                   env=dict(os.environ,N25_SAMPLES=str(dest)),check=True)
            # Failed interior proposals are handed to independent child jobs.
            # They are never accepted as leaves. A failed root gets a stronger retry.
            if key in failed:return None
            if failed:
                def reopen(node,addr):
                    if type(node)is list:
                        e,t,l,r=node
                        return [e,t,reopen(l,addr+'0'),reopen(r,addr+'1')]
                    if addr in failed:
                        pending[addr]=origins[addr]
                        del values[addr]
                        return addr
                    return node
                member['root']=reopen(member['root'],key)
            return member,pending,values,len(failed)+len(invalid)
        folder=build_stage('fit')
        result=submit(folder)
        if result is None:result=submit(build_stage('repair',True))
        if result is None and fresh and hints.exists():result=submit(build_stage('retry',True))
        if result is None and not fresh:result=submit(folder,default=True)
        if result is None:
            # Even a failed unsplit proposal can be subdivided without losing coverage.
            e=max(range(69),key=lambda j:domain[2*j+1]-domain[2*j])
            lo,hi=domain[2*e:2*e+2]
            t=10*round((lo+hi)/20)
            require(lo<t<hi,'cannot split this root')
            result=(dict(key=key,root=[e,t,key+'0',key+'1']),{key+'0':seed,key+'1':seed},{},1)
        member,pending,values,nfail=result
        children=[]
        for addr,b,entry in slots(member['root'],key,domain):
            if type(entry)is str:
                require(addr!=key and len(addr)<175 and addr in pending)
                p=pending[addr]
                if p is None:p=Path(str(path)+'.start')
                start=np.fromfile(p)
                if start.shape!=(9840,) or not np.isfinite(start).all() or np.max(np.abs(start))>4:
                    start=np.fromfile(str(path)+'.start')
                require(start.shape==(9840,) and np.isfinite(start).all(),'invalid continuation')
                atomic(work/'seeds'/(addr+'.raw'),start.tobytes())
                atomic(work/'jobs'/(addr+'.json'),dump(dict(key=addr,box=b,shape=None,count=0)))
                children.append(addr)
        require(len(children)==len(pending))
        blob=compress(member)
        atomic(work/'done'/(key+'.xz'),blob)
        meta=dict(key=key,children=children,minimum=min(values.values(),default=None),before=spec['count'],
                  leaves=len(values),elapsed=time.monotonic()-begin,bytes=len(blob),failed=nfail)
        atomic(work/'done'/(key+'.json'),dump(meta))
        print('verified member',key,'old',spec['count'],'new',len(values),'pending',len(children),
              'failed proposals',nfail,'bytes',len(blob),'seconds',round(meta['elapsed'],2),flush=True)


def worker(a,head):
    work=a.work
    start=time.monotonic();n=0
    while n<a.limit and time.monotonic()-start<a.hours*3600:
        found=False;pending=False
        for key,info in enumerate_jobs(work,head):
            if info is not None or (a.only and a.only!=key):continue
            pending=True
            with lock(work,key)as claimed:
                if not claimed:continue
                spec=json.loads((work/'jobs'/(key+'.json')).read_bytes())
                require(spec['key']==key)
                build_job(work,head,spec,a)
                n+=1;found=True;break
        if not found:
            if pending and a.watch:time.sleep(1.)
            else:break
    status(work,head)


def breadth_worker(a,head):
    """Keep only the frontier in memory. Read each completion at most once.

    All workers start from the spine. A completed record is immutable while
    workers are running. Seeing one atomically published parent is enough
    to enqueue the children. The final status and pack read the full tree.
    """
    work=a.work
    require(not a.only,'use sequential enumeration with --only')
    root,b=root_domain(head)
    tasks=[(len(k),k) for k,_,_ in slots(head['spine'],root,b)]
    heapq.heapify(tasks)
    start=time.monotonic()
    n=0
    while tasks and n<a.limit and time.monotonic()-start<a.hours*3600:
        taken=[]
        worked=False
        while tasks:
            length,key=heapq.heappop(tasks)
            path=work/'done'/(key+'.json')
            if not path.exists():
                with lock(work,key)as claimed:
                    if claimed:
                        spec=json.loads((work/'jobs'/(key+'.json')).read_bytes())
                        require(spec['key']==key)
                        build_job(work,head,spec,a)
                        n+=1
                        worked=True
                    else:
                        taken.append((length,key))
                        continue
            info=json.loads(path.read_bytes())
            require(info['key']==key)
            for child in info['children']:
                heapq.heappush(tasks,(len(child),child))
            if worked:break
        for item in taken:heapq.heappush(tasks,item)
        if not worked:
            if tasks and a.watch:time.sleep(1.)
            else:break
    status(work,head)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest='cmd',required=True)
    for name in ('plan','build','run','status','pack'):
        q=sub.add_parser(name);q.add_argument('work',type=Path)
        if name=='plan':
            q.add_argument('--node',required=True)
            q.add_argument('--source',type=Path,help='existing closing/search state. Omit for a fresh whole map')
            q.add_argument('--lens',action='store_true',help='start from the projection partition, independent jobs per old leaf')
            q.add_argument('--short',action='store_true',help='apply bridge/stress short-edge theorem on 59 or 60')
            q.add_argument('--support',action='store_true',help='apply the global support theorem to every face')
            q.add_argument('--paired',type=int,default=0,help='paired subdivisions for the involution of 59')
            q.add_argument('--feedback',action='store_true',help='use verifier sample sites to repair rejected fits')
            q.add_argument('--lens-depth',type=int,default=128,help='retain this many additional projection splits')
            q.add_argument('--cutoffs',type=Path,help='JSON dictionary of proved projection thresholds in units of 1e-5')
            q.add_argument('--allow-open', action='store_true',help='grow missing source branches from existing raw starts')
            q.add_argument('--group',type=int,default=96)
            q.add_argument('--depth',type=int,default=5,help='maximum additional depth per fresh job')
            q.add_argument('--mobile',action='store_true')
            q.add_argument('--no-build',action='store_true')
        elif name=='run':
            q.add_argument('--watch',action='store_true',help='stay available while other workers can create more tasks')
            q.add_argument('--breadth',action='store_true',help='use an incremental shortest-path-first queue')
            q.add_argument('--limit',type=int,default=10**9,help='maximum jobs this worker should handle')
            q.add_argument('--hours',type=float,default=24.)
            q.add_argument('--eps',type=int,default=1)
            q.add_argument('--starts',type=int,default=8)
            q.add_argument('--only',help='one job ID')
        elif name=='pack':
            q.add_argument('output',type=Path)
            q.add_argument('--jobs',type=int,default=1,help='parallel independent replay processes')
            q.add_argument('--batch-size',type=int,default=8,help='packets per check process')
    a=p.parse_args()
    a.work=a.work.resolve()
    if a.cmd=='plan':plan(a);return
    head=json.loads((a.work/'plan.json').read_text())
    if a.cmd=='build':compile_tools(a.work,head['mobile'],head.get('support',False),head.get('feedback',False))
    elif a.cmd=='run':(breadth_worker if a.breadth else worker)(a,head)
    elif a.cmd=='status':status(a.work,head)
    else:
        require(not status(a.work,head),'unresolved jobs')
        target=a.output
        require(not target.exists(),'destination exists')
        with TemporaryDirectory(dir=target.resolve().parent)as d:
            partial=Path(d)/'archive'
            write_archive(a.work,partial)
            replay(a.work/'combined',partial,a.jobs,a.batch_size)
            os.link(partial,target)
        print('written',target,'bytes',target.stat().st_size,flush=True)

if __name__=='__main__':main()
