"""Pack a search result or replay a joint angular-and-diagonal bound on one box."""
from pathlib import Path
from functools import lru_cache
from fractions import Fraction
import argparse, json, lzma, subprocess, sys
import numpy as np
from flint import ctx

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT))
from lens.check import A, U, words, require
from lens.union import projector
from bridge.angfast.cutoffs import values

SCALE=2**42

@lru_cache(maxsize=32)
def references(label):
    from closing.search.search import published
    return [[int(key),perm] for key,perm in published(label)[0]]

def vector(a, n):
    require(type(a) is list and len(a)==n and all(type(z) is int for z in a),'integer vector')

def input_data(data):
    """Geometry diagonal stream plus an angular suffix. Sources of all upper bounds
    are checked here or recomputed in verify.cpp. A single conditional inequality
    says nothing about coverage of the map."""
    LIMITS=values(data.get('cutoffs'))
    lab=data['map']
    require(type(lab) is int and lab in words())
    word=words()[lab]
    nb=word.split(',')
    pairs=sorted([(j,k) for j in range(25) for k in range(j+1,25)],
                 key=lambda p:chr(97+p[1]) not in nb[p[0]])
    eps=data['tolerance']
    require(type(eps) is int and 1<=eps<=2000)
    box=data['box']
    vector(box,138)
    for l,h in zip(box[::2],box[1::2]):require(580<=l<h<=1175)
    raw=data['raw']
    vector(raw,9826)
    require(max(map(abs,raw))<=2**27)
    beta=data['beta']
    vector(beta,14)
    require(min(beta)>=0 and sum(beta)<3*SCALE)
    refs=data['references']
    require(len(refs)==14)
    # The 14 assignments need not contain the closest one, and their validity
    # requires only that the reference and the permutation are legitimate.
    constant=A(0)
    linear=[A(0) for _ in pairs]
    for b,(i,p) in zip(beta,refs):
        require(type(i) is int and i in LIMITS and type(p) is str)
        perm=[ord(c)-97 for c in p]
        require(sorted(perm)==list(range(25)))
        if not b:continue
        constant+=A(b)*(22-A(LIMITS[i])/100000)
        H=projector(i)
        linear=[x-2*b*H[perm[j]][perm[k]] for x,(j,k) in zip(linear,pairs)]
    upper=round(float(constant.mid()))+2
    require(upper-4<constant<upper,'constant rounding')
    vk=[]
    for z in linear:
        k=round(float(z.mid()))
        require(abs(z-k)<1,'matrix rounding')
        vk.append(k)
    hinge=data['diagonals']
    require(len(hinge)==69)
    for row in hinge:
        vector(row,21)
        require(max(map(abs,row))<=8*SCALE and min(row[13:])>=0)
        require(sum((x*x+SCALE-1)//SCALE for x in row[8:11])<=SCALE,'axis norm')
    vector(data['knots'],69)
    require(all(0<=t<=2*SCALE for t in data['knots']))
    lines=data['angular']
    require(len(lines)<=192)
    for row in lines:
        vector(row,1+25+69+69+46)
        require(0<=row[0]<46 and max(map(abs,row[1:]))<=SCALE)
    stream=[word,eps]+box+[0]+[z for row in hinge for z in row]+[upper]+vk+raw
    stream+=[len(lines)]+data['knots']+[z for row in lines for z in row]
    return " ".join(map(str,stream))+"\n"

def packet(domain, prefix, label, eps):
    """Quantize the fitted arrays. Both .ang and .geom sidecars are optional."""
    value=Path(str(domain)+'.domain').read_text().split()
    require(value[0]==words()[label])
    box=list(map(int,value[1:139]))
    p=np.fromfile(str(prefix)+'.raw')
    require(p.shape==(9840,) and np.isfinite(p).all(),'invalid numerical trial')
    # Only proposals are bounded here. The exact checker sees the modified
    # numbers and still rejects out-of-range stored witnesses in input_data.
    v=np.clip(p[:-14],-2.,2.)
    m=v[7825:].reshape(69,29)
    np.maximum(m[:,:15],0.,out=m[:,:15])
    raw=np.rint(v*2**26).astype(np.int64).tolist()
    weights=np.clip(p[-14:],0.,2.)
    weights*=min(1.,2./max(1.,float(weights.sum())))
    beta=np.rint(weights*SCALE).astype(np.int64).tolist()
    angular=[]
    knots=[0]*69
    path=Path(str(prefix)+'.ang')
    if path.exists():
        a=path.read_text().splitlines(); require(int(a[0])==len(a)-2)
        k=np.fromstring(a[1],sep=' ')
        require(k.shape==(69,) and np.isfinite(k).all())
        knots=np.rint(np.clip(k,0.,2.)*SCALE).astype(np.int64).tolist()
        for row in a[2:]:
            q=np.fromstring(row,sep=' ')
            require(q.shape==(211,) and np.isfinite(q).all() and 0<=q[0]<46)
            if q[1]<=0:continue
            with np.errstate(over='raise',invalid='raise'):
                line=q[1]*q[2:]
                line/=max(1.,float(np.max(np.abs(line))))
                u=np.rint(line*SCALE).astype(np.int64).tolist()
            if any(u):angular.append([int(q[0]),*u])
    path=Path(str(prefix)+'.geom')
    diagonal=[[0]*21 for _ in range(69)]
    if path.exists():
        a=path.read_text().splitlines()
        require(int(a[0])==8 and len(a)==70)
        for e,row in enumerate(a[1:]):
            q=np.fromstring(row,sep=' ')
            require(q.shape==(33,) and np.isfinite(q).all())
            require(abs(q[14])<1e-12 and abs(q[15]-.09)<1e-12 and abs(q[16]+.09)<1e-12)
            q=np.clip(q[1:14],-8.,8.).tolist()+np.clip(q[17:25],0.,8.).tolist()
            norm=sum(x*x for x in q[8:11])**.5
            q[8:11]=[x/max(1.,norm*(1+3.e-12)) for x in q[8:11]]
            diagonal[e]=[round(v*SCALE)for v in q]
    return dict(map=label,box=box,tolerance=eps,raw=raw,beta=beta,references=references(label),
                diagonals=diagonal,knots=knots,angular=angular)

def build(work):
    exe=work.resolve()/'verify'
    subprocess.run(['g++','-std=c++20','-O3','-march=native',str(HERE/'verify.cpp'),'-o',str(exe)],check=True)
    return exe

def check(exe, data, exact=False):
    stream=input_data(data)
    result=subprocess.check_output([str(exe)],input=stream,text=True)
    m,faces,other,charge=map(int,result.split())
    margin=Fraction(m,SCALE)-U
    print('map',data['map'],'numerator',m,'margin',float(margin),'visits',faces,other,'charge',charge,flush=True)
    if exact:require(margin>0,'not closed')
    return m,faces,other,charge

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder',type=Path)
    p.add_argument('keys',nargs='+')
    p.add_argument('--build',action='store_true')
    p.add_argument('--write',action='store_true')
    p.add_argument('--only-pack',action='store_true')
    p.add_argument('--exact',action='store_true')
    p.add_argument('--eps',type=int,default=10)
    a=p.parse_args()
    exe=build(a.folder) if a.build else a.folder.resolve()/'verify'
    for k in a.keys:
        out=a.folder/(k+'.xz')
        if a.write:
            stem=k.split('.')[0]
            data=packet(a.folder/stem,a.folder/k,int(stem.split('_')[0]),a.eps)
            out.write_bytes(lzma.compress(json.dumps(data,separators=(',',':')).encode()))
            text=input_data(data)
            (a.folder/(k+'.txt')).write_text(text)
        if not a.only_pack:
            check(exe,json.loads(lzma.decompress(out.read_bytes())),a.exact)
