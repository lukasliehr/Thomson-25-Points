"""Short replay from the 1,038 common-label words to the eleven final cases.

No earlier leaf ledger is assumed. The legacy witnesses are inputs to a
fresh directed verification. This route needs the support theorem and
the first direct shell before any of the comparisons.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
import io
import lzma
from pathlib import Path
import subprocess
import sys
import time
from tempfile import TemporaryDirectory
import numpy as np

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT))
from consistency.check import words, text_for, read_bundle, INTS
from enclosure.codec import decode
from lens import union
from lens.check import require, U
from bridge.weak.limits import LIMITS


def initial(word):
    a=[set(ord(x)-97 for x in row) for row in word.split(',')]
    pairs=[]
    for i in range(25):
        reached={i}
        for d in range(1,6):
            more=set.union(*(a[j] for j in reached))-reached
            for j in more:
                if j>i:pairs.append((i,j,d))
            reached|=more
        for j in range(i+1,25):
            if j not in reached:pairs.append((i,j,5))
    pairs.sort(key=lambda t:(t[2]>1,t[0],t[1]))
    require(len(pairs)==300 and sum(d==1 for i,j,d in pairs)==69)
    return [(580,1175) if d==1 else ((0,0,925,1200,1500,1750)[d],2000)for i,j,d in pairs]


def plain(k,word,box,blob,key):
    require(len(blob)==4*INTS and len(box)==300)
    v=np.frombuffer(blob,dtype='<i4')
    packed=np.zeros(9826,dtype='<i4')
    packed[:7800].reshape(13,25,24)[:,:,:16]=v[:5200].reshape(13,25,16)
    packed[7800:]=v[5200:]
    line=f'{key} {k} {word} 0 1 '+'0 '*300+' '.join(str(x) for pair in box for x in pair)
    return key,k,0,Q(0),line.encode()+b'\n'+packed.tobytes()


def trees(path,unused):
    src=io.BytesIO(decode(lzma.decompress(path.read_bytes())))
    count=int(src.readline())
    require(count>0)
    def visit(k,word,key,box):
        require(len(key)<110,'tree depth')
        tag=src.readline().split()
        if len(tag)==2 and tag[0]==b'L':
            yield plain(k,word,box,src.read(INTS*4),key)
            return
        require(len(tag)==3 and tag[0]==b'S','invalid node')
        e,t=map(int,tag[1:])
        require(0<=e<300)
        a,b=box[e]
        require(a<t<b,'interior cut')
        for i,pair in enumerate(((a,t),(t,b))):
            branch=box.copy()
            branch[e]=pair
            yield from visit(k,word,key+str(i),branch)
    for _ in range(count):
        k=int(src.readline())
        word=unused.pop(k)[1]
        yield from visit(k,word,str(k)+'_',initial(word))
    require(not src.read(),'unexpected tree bytes')


def singles(path,unused):
    for k,data in read_bundle(path,words()).items():
        word=unused.pop(k)[1]
        header,blob=data.split(b'\n',1)
        require(int(header.split()[0])==k)
        yield plain(k,word,initial(word),blob,str(k)+'_')


def projected(path,unused,k):
    require(unused.pop(k)[1]==union.words()[k])
    domains={}
    cases,_=union.load(path,{k},domains)
    require(cases.keys()==domains.keys() and cases)
    for key,(j,b,tol,_,contents) in cases.items():
        require(j==k and b>0)
        matches=domains[key]['matches']
        limit=Q(sum(LIMITS[l]*w for l,_,w in matches),100000*sum(w for _,_,w in matches))
        benefit=Q(b,100000)*(limit-600*Q('5.1e-10'))
        yield key,k,b,benefit,contents


def run(exe,root,jobs):
    unused=words()
    results=[]
    def worker(args):
        part,rows=args
        if not rows:return []
        dest=root/f'batch{part}'
        with dest.open('wb') as out:
            for row in rows:out.write(row[-1])
        p=subprocess.run([exe,dest],capture_output=True,text=True)
        require(p.returncode==0,('directed check failed',rows[0][0],p.stderr[-300:]))
        margins=[]
        for row,line,audit in zip(rows,p.stdout.splitlines(),p.stderr.splitlines(),strict=True):
            key,k,b,delta,_=row
            name,lab,coef,m,eps,_,nodes=line.split()
            ah=audit.split()
            require(name==key==ah[0] and int(lab)==k and int(coef)==b and int(m)==int(ah[1])<=int(ah[2]))
            gap=Q(int(m),1<<42)+delta-U
            require(gap>0,('failed certificate',key,gap))
            margins.append(gap)
        return margins
    with ThreadPoolExecutor(jobs) as pool:
        def replay(source,path):
            t=time.monotonic()
            rows=list(source)
            margins=sum(pool.map(worker,[(j,rows[j::jobs]) for j in range(jobs)]),[])
            require(0<len(margins)==len(rows))
            results.append((len(margins),min(margins)))
            print(str(path.relative_to(ROOT)),len(margins),'least margin',min(margins),
                  'seconds',round(time.monotonic()-t,1),flush=True)
        for path in sorted((ROOT/'consistency').glob('batch*.xz')):
            replay(singles(path,unused),path)
        for pattern in ('frontier/trees.xz','enclosure/closed.xz','rigorous/closed*.xz',
                        'remaining/extra*.xz','refined/extra*.xz','closing/extra*.xz'):
            for path in sorted(ROOT.glob(pattern)):replay(trees(path,unused),path)
        for k in (70,73,1922,2462,66,13002487):
            folder={66:'wide',13002487:'bridge/fours'}.get(k,'closing')
            path=ROOT/folder/f'local{k}.xz'
            replay(projected(path,unused,k),path)
    require(len(unused)==11 and text_for(unused)==(ROOT/'bridge/left.txt').read_text(),'remaining maps')
    print('Verified',1038-len(unused),'maps on',sum(n for n,v in results),'leaves. Least margin',
          min(v for n,v in results),'Remaining',*sorted(unused))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs',type=int,default=4)
    a=p.parse_args()
    require(sys.byteorder=='little' and 1<=a.jobs<=64)
    with TemporaryDirectory() as d:
        root=Path(d)
        exe=root/'price'
        subprocess.run(['g++','-std=c++20','-O3','-march=native','-ffp-contract=off','-fno-math-errno',
                        '-DSPEED_AUDIT','-DN25_SUPPORT',ROOT/'bridge/speed/price.cpp','-o',exe],check=True)
        run(exe,root,a.jobs)


if __name__=='__main__':main()
