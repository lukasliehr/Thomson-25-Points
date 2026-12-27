"""Portable, bounded-memory archive and verifier for compressed binary subtrees."""
from __future__ import annotations

import json
import lzma
import struct
import subprocess
from collections import Counter, deque
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

from packet import SCALE,U,input_data,require,words
from subtree import box
from bridge.angfast.check import fast_build
from bridge.angfast.fold import three

MAGIC=b'N25-Angular-1\n'
MAX_MEMBER=128*1024*1024


def dump(obj):
    return json.dumps(obj,separators=(',',':'),ensure_ascii=True).encode()


def compress(obj):
    return lzma.compress(dump(obj),preset=2)


def map_box(label,short=False):
    """Apply just the proved restrictions from bridge/stress/check.py."""
    bounds=[580,1175]*69
    require(type(short) is bool,'invalid domain flag')
    if not short:return bounds
    require(label in (59,60),'short-edge theorem does not apply')
    from bridge.stress.check import transported_edge, word
    require(word(label)==words()[label],'short-edge labeling')
    links=word(label).split(',')
    edges=[(i,j) for i in range(25) for j in range(i+1,25) if chr(97+j) in links[i]]
    require(len(edges)==69 and edges[0]==(0,1))
    bounds[1]=885 if label==59 else 880
    if label==59:
        e=transported_edge()
        require(e==(20,24))
        bounds[2*edges.index(e)+1]=885
    return bounds


def root_domain(plan):
    """No unverified boundary is introduced at the root.

    For a proper subtree the result is conditional on the displayed cuts.
    """
    label=plan['map']
    require(type(label) is int and label in words(),'unknown map')
    node=str(label)+'_'
    bounds=map_box(label,plan.get('short',False))
    for edge,t,bit in plan['ancestors']:
        require(type(bit) is int and bit in (0,1),'side')
        bounds=box(bounds,edge,t,bit)
        node+=str(bit)
    require(node==plan['node'],'inconsistent root')
    return node,bounds


def slots(tree,key,bounds):
    """Traverse and validate all split positions. Leaves may be packet
    dictionaries or references to children in the archive."""
    require(len(key)<190,'path too deep')
    if type(tree) is list:
        if len(tree)==5:
            for child,(name,domain) in zip(tree[2:],three(key,bounds,*tree[:2]),strict=True):
                yield from slots(child,name,domain)
            return
        require(len(tree)==4,'branch')
        e,t,l,r=tree
        yield from slots(l,key+'0',box(bounds,e,t,0))
        yield from slots(r,key+'1',box(bounds,e,t,1))
    else:
        require(type(tree) is dict or tree==key,'leaf type or location')
        yield key,bounds,tree


def expand(data,domain,payload,refs):
    require(type(payload) is dict)
    d=dict(payload,map=data['map'],references=refs,box=domain)
    d['cutoffs']=data.get('cutoffs')
    d.setdefault('diagonals',[[0]*21]*69)
    d.setdefault('angular',[])
    d.setdefault('knots',[0]*69)
    return d


def rows(head,member,key,bounds):
    require(member['key']==key,'unexpected member')
    require(type(member['root']) is not str,'self reference')
    packets=[]
    children=[]
    for name,b,element in slots(member['root'],key,bounds):
        if type(element) is str:
            children.append((name,b))
        else:
            d=expand(head,b,element,head['references'])
            packets.append((name,input_data(d)))
    return packets,children


def measure(exe,packets):
    """Independent directed comparisons, one numeric result per packet.
    Also check the sample audit count and its pairwise comparisons."""
    if not packets:return {}
    process=subprocess.run([exe],input=''.join(v for _,v in packets),text=True,capture_output=True)
    require(process.returncode==0,'verifier failed '+process.stderr[-400:])
    values={}
    for (name,_),out,log in zip(packets,process.stdout.splitlines(),process.stderr.splitlines(),strict=True):
        m,faces,intervals,charge=map(int,out.split())
        n,upper,eps=map(int,log.split())
        require(m==n and m<=upper,'sample audit failed')
        values[name]=m
    return values


def positive(m):
    return m*U.denominator>SCALE*U.numerator


def write_archive(work,out):
    """Transport only the immutable root, split positions, and accepted leaves.
    The queue, source tree, all fitted vectors and verification logs stay behind.
    """
    plan=json.loads((work/'plan.json').read_text())
    root,bounds=root_domain(plan)
    head={k:plan[k] for k in ('map','node','ancestors','references','spine')}
    if "cutoffs" in plan:head["cutoffs"]=plan["cutoffs"]
    if "short" in plan:head["short"]=plan["short"]
    stats=Counter()
    def emit(key,b):
        item=work/'done'/(key+'.xz')
        require(item.is_file() and (work/'done'/(key+'.json')).is_file(),f'job {key} has not finished')
        blob=item.read_bytes()
        require(len(blob)<=MAX_MEMBER)
        handle.write(struct.pack('<Q',len(blob)))
        handle.write(blob)
        data=json.loads(lzma.decompress(blob))
        require(data['key']==key and type(data['root']) is not str)
        stats['members']+=1
        for child,b2,v in slots(data['root'],key,b):
            if type(v) is str:emit(child,b2)
            else:stats['leaves']+=1
    with out.open('xb') as handle:
        handle.write(MAGIC)
        handle.write(dump(head)+b'\n')
        for key,b,item in slots(head['spine'],root,bounds):
            require(type(item) is str,'spine must link members')
            emit(key,b)
    return stats


def _batches(src,head,root,bounds,stats,block):
    """Streaming preorder traversal. Keep one expanded member at a time."""
    stack=[]
    for key,b,item in slots(head['spine'],root,bounds):
        require(type(item) is str,'spine must link members')
        stack.append((key,b))
    stack.reverse()
    batch=[]
    while stack:
        key,domain=stack.pop()
        n=struct.unpack('<Q',src.read(8))[0]
        require(0<n<=MAX_MEMBER,'member size')
        blob=src.read(n)
        require(len(blob)==n,'truncated archive member')
        data=json.loads(lzma.decompress(blob))
        require(data['key']==key and type(data['root']) is not str,'unexpected member')
        stats['members']+=1
        children=[]
        for name,b,element in slots(data['root'],key,domain):
            if type(element) is str:children.append((name,b))
            else:
                batch.append((name,b,element))
                if len(batch)==block:
                    yield batch
                    batch=[]
        stack.extend(reversed(children))
        del data
    if batch:yield batch
    require(not src.read(1),'trailing data')


def _check_batch(exe,header,payload):
    # Also validate every projection assignment and recompute its coefficients.
    entries=[(key,input_data(expand(header,bounds,d,header['references'])))
             for key,bounds,d in payload]
    return list(measure(exe,entries).items())


def _checked_batches(exe,head,payloads,jobs):
    """Process pool work is independent of search and of the input job sizes.
    Yield completed checks in archive order, including for tied minima.
    """
    header={k:head[k] for k in ('map','references')}
    header['cutoffs']=head.get('cutoffs')
    if jobs==1:
        for batch in payloads:yield batch,_check_batch(exe,header,batch)
        return
    with ProcessPoolExecutor(max_workers=jobs,mp_context=get_context('fork'))as pool:
        pending=deque()
        for batch in payloads:
            pending.append((batch,pool.submit(_check_batch,exe,header,batch)))
            if len(pending)>=2*jobs:
                expected,result=pending.popleft()
                yield expected,result.result()
        while pending:
            expected,result=pending.popleft()
            yield expected,result.result()


def replay(exe,file,jobs=1,batch_size=8):
    """Verify every terminal region reconstructed from the root of the archive.
    A successful return entails both coverage and strict numerical comparisons.
    """
    require(type(jobs)is int and jobs>0 and type(batch_size)is int and batch_size>0,'parallel settings')
    stats=Counter(); minimum=None
    with file.open('rb') as src:
        require(src.readline()==MAGIC,'wrong format')
        head=json.loads(src.readline())
        root,bounds=root_domain(head)
        payloads=_batches(src,head,root,bounds,stats,batch_size)
        for expected,result in _checked_batches(exe,head,payloads,jobs):
            for (name,_,_),(checked,m) in zip(expected,result,strict=True):
                require(name==checked and positive(m),f'failed at {name}')
                stats['leaves']+=1
                minimum=m if minimum is None else min(minimum,m)
        require(minimum is not None,'empty archive')
    print('verified',root,'leaves',stats['leaves'],'members',stats['members'],'smallest numerator',minimum,
          'margin',float(Fraction(minimum,SCALE)-U),flush=True)
    if head['ancestors']:
        print('conditional on edge / thousandths / upper-side-bit',head['ancestors'],flush=True)
    return root,stats,minimum


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--support',action='store_true',help='use the global .584 circumradius bound')
    p.add_argument('--jobs',type=int,default=1,help='parallel arithmetic checks on the selected Linux CPU set')
    p.add_argument('--batch-size',type=int,default=8,help='packets per check process')
    p.add_argument('archives',nargs='+',type=Path)
    a=p.parse_args()
    with TemporaryDirectory() as work:
        exe=fast_build(Path(work),a.support)
        for file in a.archives:replay(exe,file,a.jobs,a.batch_size)
