"""Small binary covers with directed verification of every quantized leaf.

Only replay() is needed to verify a delivered artifact. The input is a
complete preorder tree on a full map. All arithmetic proof input is
reconstructed from coefficients and recomputed boxes.
"""
from pathlib import Path
import argparse
from concurrent.futures import ProcessPoolExecutor
from collections import deque, Counter
from multiprocessing import get_context
from fractions import Fraction as Q
import json
import lzma
import os
import struct
import sys
import time
from tempfile import TemporaryDirectory
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0,str(ROOT))
sys.path.insert(0,str(ROOT/'bridge/angfast'))
from archive import expand, measure, positive, dump, require, words, SCALE, U, map_box
from bridge.angfast.check import fast_build
from bridge.angfast.packet import input_data
from bridge.angfast.cutoffs import values
from bridge.angfast.fold import three
from bridge.shards import stream as open_stream
from subtree import box

MAGIC=b'N25 complete map 1\n'
RAW=9826
G=69*21
FIXED=4+RAW+14+G+69
ANG=210
MAXROWS=256


def join(row):
    raw=row['raw']
    beta=row['beta']
    hinges=row.get('diagonals',[[0]*21]*69)
    knots=row.get('knots',[0]*69)
    angles=row.get('angular',[])
    return [26,42,row['tolerance'],len(angles),*raw,*beta,
            *(x for line in hinges for x in line),*knots,*(x for line in angles for x in line)]


def dense(elements):
    w=max(map(len,elements))
    require((w-FIXED)%ANG==0 and 0<=w-FIXED<=192*ANG)
    data=np.zeros((len(elements),w),dtype='<i8')
    for i,row in enumerate(elements):
        require(len(row)==FIXED+ANG*row[3])
        data[i,:len(row)]=row
    return data


def round_proposals(data,r,e):
    if (r,e)==(26,42):
        return data.copy()
    d=data.copy()
    d[:,0]=r
    d[:,1]=e
    def rounded(a,b):
        if not b:
            return a
        return (a+(1<<(b-1)))>>b
    d[:,4:4+RAW]=rounded(data[:,4:4+RAW],26-r)
    d[:,4+RAW:]=rounded(data[:,4+RAW:],42-e)
    # Keep unit-vector tests conservative by truncating toward zero.
    for j in (8,9,10):
        sel=slice(4+RAW+14+j,4+RAW+14+G,21)
        x=data[:,sel]
        d[:,sel]=np.sign(x)*(np.abs(x)>>(42-e))
    d[:,FIXED::ANG]=data[:,FIXED::ANG]
    return d


def unpack(row):
    r,e,tol,k=map(int,row[:4])
    require(0<=r<=26 and 0<=e<=42 and 0<=k<=192 and FIXED+k*ANG<=len(row),'field range')
    a=4+RAW
    require(-(2<<r)<=int(row[4:a].min()) and int(row[4:a].max())<=2<<r,'raw overflow')
    require(-(8<<e)<=int(row[a:FIXED].min()) and int(row[a:FIXED].max())<=8<<e,'price overflow')
    raw=(row[4:4+RAW]<<(26-r)).tolist()
    beta=(row[a:a+14]<<(42-e)).tolist()
    a+=14
    hinges=(row[a:a+G]<<(42-e)).reshape(69,21).tolist()
    knots=(row[a+G:FIXED]<<(42-e)).tolist()
    lines=row[FIXED:FIXED+k*ANG].copy().reshape(k,ANG)
    if k:
        require(-(1<<e)<=int(lines[:,1:].min()) and int(lines[:,1:].max())<=1<<e,'angle overflow')
    lines[:,1:]<<=42-e
    return dict(raw=raw,tolerance=tol,beta=beta,diagonals=hinges,knots=knots,angular=lines.tolist())


def encode(data,preset):
    require(data.dtype==np.dtype('<i8'))
    # The harmonic factors and spline prices vary smoothly between neighboring leaves.
    d=data.copy()
    d[1:,4:4+RAW]-=data[:-1,4:4+RAW]
    z=((d<<1)^(d>>63)).view('<u8').view('u1').reshape(-1,8)
    payload=lzma.compress(z.T.tobytes(),preset=preset)
    return struct.pack('<III',len(data),data.shape[1],len(payload))+payload


def decode(blob):
    n,w,size=struct.unpack('<III',blob[:12])
    require(1<=n<=MAXROWS and FIXED<=w<=FIXED+192*ANG and (w-FIXED)%ANG==0)
    require(0<size==len(blob)-12)
    planes=np.frombuffer(lzma.decompress(blob[12:]),dtype='u1').reshape(8,n*w)
    z=np.ascontiguousarray(planes.T).view('<u8').reshape(n,w)
    data=((z>>1)^(np.uint64(0)-(z&1))).view('<i8')
    data[:,4:4+RAW]=data[:,4:4+RAW].cumsum(axis=0)
    return data


def decode_record(src):
    hdr=src.read(12)
    n,w,size=struct.unpack('<III',hdr)
    require(1<=n<=MAXROWS and FIXED<=w<=FIXED+192*ANG and 0<size<=128*1024**2)
    return n,hdr+src.read(size)


def initial(head):
    lab=head['map']
    require(type(lab)is int and lab in words(),'map')
    require(head['word']==words()[lab],'cyclic word')
    values(head['cutoffs'])
    # For 59 and 60 allow only the independently proved short-edge cuts.
    return str(lab)+'_', map_box(lab,head.get('short',False))


def ordered(tree,head):
    """0 is a leaf. Tags 1..69 are ordinary splits. Tags 70..138 are folded."""
    root,b=initial(head)
    pos=0
    folded=0
    count=0
    def visit(key,interval):
        nonlocal pos,folded,count
        require(len(key)<190 and pos<len(tree),'unexpected end or depth')
        tag=tree[pos]
        pos+=1
        if tag==0:
            count+=1
            yield key,interval
            return
        cut=struct.unpack_from('<H',tree,pos)[0]
        pos+=2
        if tag>=70:
            folded+=1
            for child,domain in three(key,interval,tag-70,cut):
                yield from visit(child,domain)
            return
        for bit in (0,1):
            yield from visit(key+str(bit),box(interval,tag-1,cut,bit))
    yield from visit(root,b)
    require(pos==len(tree),'unused split data')
    require(pos==4*count-3-3*folded,'cover length')
    if folded:print('Symmetric cuts',folded,flush=True)


def _verify(exe,head,keys,data):
    packets=[]
    require(len(keys)==len(data))
    for (name,b),row in zip(keys,data):
        d=expand(head,b,unpack(row),head['references'])
        packets.append((name,input_data(d)))
    scores=measure(exe,packets)
    require([k for k,_ in keys]==list(scores),'results omitted or reordered')
    return scores


def _check(exe,head,keys,blob):
    scores=_verify(exe,head,keys,decode(blob))
    for name,m in scores.items():
        require(positive(m),f'failed strict bound at {name}')
    return min(scores.values()),len(scores)


def stream(fn,executor,jobs,items):
    """Use a bounded queue and emit results in input order."""
    pending=deque()
    for args in items:
        pending.append(executor.submit(fn,*args))
        if len(pending)>=2*jobs:
            yield pending.popleft().result()
    while pending:
        yield pending.popleft().result()


def replay(exe,path,jobs,expected=None):
    """The verifier. No search data or stored numerical ledger is used."""
    with open_stream(path) as f:
        require(f.readline()==MAGIC,'cover format')
        head=json.loads(f.readline())
        require(expected is None or head['map']==expected,'map mismatch')
        n=struct.unpack('<I',f.read(4))[0]
        require(0<n<2**31)
        tree=f.read(n)
        require(len(tree)==n)
        leaves=ordered(tree,head)
        def blocks():
            while True:
                k=next(leaves,None)
                if k is None:break
                number,blob=decode_record(f)
                keys=[k]
                for _ in range(number-1):
                    t=next(leaves,None)
                    require(t is not None,'excess rows')
                    keys.append(t)
                yield exe,head,keys,blob
            require(not f.read(1),'unused witness data')
        count=total=0
        low=None
        with ProcessPoolExecutor(jobs,mp_context=get_context('fork')) as pool:
            for m,k in stream(_check,pool,jobs,blocks()):
                count+=k
                total+=1
                low=m if low is None else min(low,m)
                if total%20==0:print('Verified',count,'regions',flush=True)
        require(count>0 and positive(low),'complete cover')
    print('Map',head['map'],'leaves',count,'least numerator',low,'margin',float(Q(low,SCALE)-U),
          'cutoffs',head['cutoffs'],flush=True)
    return head['map'],count,low


def inspect(path,expected,count):
    """Reconstruct the full partition and check block lengths, without pricing."""
    with open_stream(path) as f:
        require(f.readline()==MAGIC,'cover format')
        head=json.loads(f.readline())
        require(head['map']==expected,'map mismatch')
        n=struct.unpack('<I',f.read(4))[0]
        require(0<n<2**31)
        tree=f.read(n)
        require(len(tree)==n)
        require(sum(1 for _ in ordered(tree,head))==count,'partition length')
        rows=0
        while rows<count:
            length,blob=decode_record(f)
            require(len(blob)==12+struct.unpack_from('<I',blob,8)[0],'truncated record')
            rows+=length
        require(rows==count and not f.read(1),'record count')
    print('Inspected partition',expected,count,'regions')


# Everything below this line except the CLI is for certificate production.
def _convert(exe,head,batch,r,e,preset,trim):
    keys=[(k,b) for k,b,_ in batch]
    data=dense([join(payload) for _,_,payload in batch])
    trial=round_proposals(data,r,e)
    if trim:
        from finish.trim import compact
        compact(trial,r,e,RAW,FIXED,ANG,trim)
    try:
        scores=_verify(exe,head,keys,trial)
    except (ValueError,ArithmeticError,OverflowError):
        scores={k:-1 for k,b in keys}
    failed=[i for i,(k,b) in enumerate(keys) if not positive(scores[k])]
    if trim and failed:
        trial[failed]=round_proposals(data[failed],r,e)
        corrections=_verify(exe,head,[keys[i] for i in failed],trial[failed])
        scores.update(corrections)
        failed=[i for i in failed if not positive(scores[keys[i][0]])]
    if failed:
        trial[failed]=data[failed]
        corrections=_verify(exe,head,[keys[i] for i in failed],trial[failed])
        scores.update(corrections)
    require(all(positive(m) for m in scores.values()),'failed original witness')
    blob=encode(trial,preset)
    require(np.array_equal(decode(blob),trial),'compression')
    return blob,min(scores.values()),len(keys),len(failed)


def pack(exe,work,path,jobs,batch_size,r,e,preset,limit=None,trim=0):
    plan=json.loads((work/'plan.json').read_bytes())
    require(not plan['ancestors'] and plan['node']==str(plan['map'])+'_','only whole maps')
    head={k:plan[k] for k in ('map','references')}
    head['word']=words()[plan['map']]
    head['cutoffs']=values(plan.get('cutoffs'))
    if 'short' in plan:head['short']=plan['short']
    root,b=initial(head)
    tree=bytearray()
    folded=0
    def descend(node,key,domain):
        nonlocal folded
        require(len(key)<190)
        if type(node)is str:
            require(node==key)
            p=work/'done'/(key+'.xz')
            require(p.exists() and p.with_suffix('.json').exists(),f'open job {key}')
            entry=json.loads(lzma.decompress(p.read_bytes()))
            require(entry['key']==key and type(entry['root']) is not str)
            yield from descend(entry['root'],key,domain)
        elif type(node)is list:
            if len(node)==5:
                folded+=1
                v,h=node[:2]
                tree.extend(struct.pack('<BH',70+v,h))
                for child,(name,b) in zip(node[2:],three(key,domain,v,h),strict=True):
                    yield from descend(child,name,b)
                return
            v,h,l,u=node
            tree.extend(struct.pack('<BH',v+1,h))
            yield from descend(l,key+'0',box(domain,v,h,0))
            yield from descend(u,key+'1',box(domain,v,h,1))
        else:
            require(type(node)is dict)
            tree.append(0)
            yield key,domain,node
    def batch():
        g=[]
        for t in descend(plan['spine'],root,b):
            g.append(t)
            if len(g)==batch_size:
                yield exe,head,g,r,e,preset,trim
                g=[]
        if g:yield exe,head,g,r,e,preset,trim
    count=retained=blocks=0
    low=None
    with TemporaryDirectory(dir=path.parent) as temp,ProcessPoolExecutor(jobs,mp_context=get_context('fork')) as pool:
        body=Path(temp)/'body'
        with body.open('wb') as f:
            for blob,m,n,bad in stream(_convert,pool,jobs,batch()):
                f.write(blob)
                count+=n
                blocks+=1
                retained+=bad
                low=m if low is None else min(low,m)
                if blocks%8==0 or blocks==1:
                    print('Prepared',count,'regions,',retained,'full-precision, bytes',f.tell(),'minimum',low,flush=True)
                if limit and blocks>=limit:
                    print('Benchmark only. No output published.')
                    return
        require(count>0 and len(tree)==4*count-3-3*folded)
        dest=Path(temp)/'complete'
        with dest.open('wb') as out,body.open('rb') as f:
            out.write(MAGIC)
            out.write(dump(head)+b'\n')
            out.write(struct.pack('<I',len(tree)))
            out.write(tree)
            while chunk:=f.read(1<<20):out.write(chunk)
        os.link(dest,path)
        print('Pack',head['map'],count,retained,low,path.stat().st_size,flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file',type=Path)
    parser.add_argument('--map',type=int)
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--from-work',type=Path)
    parser.add_argument('--size',type=int,default=64)
    parser.add_argument('--bits',type=int,nargs=2,default=(21,27))
    parser.add_argument('--preset',type=int,default=1)
    parser.add_argument('--trim',type=int,choices=(0,1,2,3),default=0,help='try lower-rank and coarser witnesses')
    parser.add_argument('--limit',type=int)
    parser.add_argument('--support',action='store_true',help='use the support bound .584 instead of .607')
    a=parser.parse_args()
    require(1<=a.jobs<=64 and 1<=a.size<=MAXROWS)
    require(1<=a.bits[0]<=26 and 1<=a.bits[1]<=42)
    require(not a.trim or a.bits[0]>=16 and a.bits[1]>=20)
    with TemporaryDirectory() as root:
        exe=fast_build(Path(root),a.support)
        print('Face circumradius in thousandths',584 if a.support else 607,flush=True)
        if a.from_work:
            pack(exe,a.from_work,a.file,a.jobs,a.size,*a.bits,a.preset,a.limit,a.trim)
        else:
            replay(exe,a.file,a.jobs,a.map)


if __name__=='__main__':main()
