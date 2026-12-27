"""Read-only import of closing/search trees for the angular optimizer."""
from functools import lru_cache
from pathlib import Path
import numpy as np
import sys
import os

from adapt import ROOT
sys.path.insert(0,str(ROOT))
from lens.check import require,words
from lens.union import projector
from bridge.angfast.cutoffs import values
from packet import references


def source_box(source,key):
    """The root domain of any existing node in a map's binary cut tree."""
    label,suffix=key.split('_')
    require(label==str(int(label)) and set(suffix)<=set('01'),'invalid node')
    domain=[580,1175]*69
    path=[]
    for d,bit in enumerate(suffix):
        parent=source/(label+'_'+suffix[:d]+'.node')
        tag,edge,t=parent.read_text().split()
        e,t=int(edge),int(t)
        require(tag=='S' and 0<=e<69 and domain[2*e]<t<domain[2*e+1], 'bad ancestor')
        path.append([e,t,int(bit)])
        domain[2*e+1-int(bit)]=t
    return domain,path


def read_shape(source,key,allow_open=False):
    """An incomplete branch must be handled as a fresh job, never counted closed."""
    p=source/(key+'.node')
    if not p.exists():
        require(allow_open and (source/(key+'.raw')).is_file(),f'open node {key}')
        return None
    t=p.read_text().split()
    if t[0]=='L':
        require((source/(key+'.raw')).is_file(),f'no witness for {key}')
        return 1
    require(len(t)==3 and t[0]=='S','invalid split')
    return [int(t[1]),int(t[2]),read_shape(source,key+'0',allow_open),
            read_shape(source,key+'1',allow_open)]


def descend(shape,key):
    if isinstance(shape,list):
        yield from descend(shape[2],key+'0')
        yield from descend(shape[3],key+'1')
    else:
        yield key


def mean_start(samples):
    """Average the positive semidefinite harmonic matrices before taking a new factor."""
    values=np.asarray(samples,dtype=float)
    require(values.shape==(len(samples),9840))
    if len(samples)==1:return values[0]
    h=values[:,:7800].reshape(len(samples),13,25,24)
    mat=np.mean(h@h.transpose(0,1,3,2),axis=0)
    eig,Q=np.linalg.eigh(mat)
    z=Q[:,:,::-1][:,:,:24]*np.sqrt(np.maximum(0,eig[:,::-1][:,:24]))[:,None,:]
    z[:,:,0]*=np.where(z[:,:,0].sum(axis=1)<0,-1.,1.)[:,None]
    return np.r_[z.ravel(),values[:,7800:].mean(axis=0)]


@lru_cache(maxsize=32)
def ref_text(label,table):
    LIMITS=dict(table)
    nb=words()[label].split(',')
    pairs=sorted([(j,k) for j in range(25) for k in range(j+1,25)],
                 key=lambda p:chr(97+p[1]) not in nb[p[0]])
    lines=[]
    for l,w in references(label):
        perm=[ord(c)-97 for c in w]
        H=projector(l)
        row=[22-LIMITS[l]/1e5]+[float(H[perm[i]][perm[k]].mid())for i,k in pairs]
        lines.append(' '.join(map(str,row)))
    return '\n'.join(lines)+'\n'


def materialize(prefix,source,key,domain,shape,nstarts=8,seed=None,cutoffs=None):
    """Prepare a fresh disposable root. Only internal split metadata are copied."""
    label=int(key.split('_')[0])
    path=Path(str(prefix)+'.tree')
    path.mkdir(parents=True)
    leaves=[]
    def visit(branch,name):
        if isinstance(branch,list):
            e,t,l,r=branch
            (path/(name+'.node')).write_text(f'S {e} {t}\n')
            visit(l,name+'0')
            visit(r,name+'1')
        elif branch:
            (path/(name+'.node')).write_text('L\n')
            child=(source/(key+name[1:]+'.raw')).resolve()
            (path/(name+'.raw')).symlink_to(child)
            leaves.append(child)
    visit(shape,'r')
    if seed is None:
        if leaves:
            selected=[leaves[i]for i in np.linspace(0,len(leaves)-1,min(len(leaves),nstarts),dtype=int)]
        else:
            selected=[source/(key+'.raw')]
        start=mean_start([np.fromfile(p)for p in selected])
    else:
        start=np.fromfile(seed)
    require(start.shape==(9840,))
    start.tofile(str(prefix)+'.start')
    Path(str(prefix)+'.domain').write_text(words()[label]+'\n'+''.join(f'{l} {h}\n'for l,h in zip(domain[::2],domain[1::2])))
    Path(str(prefix)+'.ref').write_text(ref_text(label,tuple(sorted(values(cutoffs).items()))))


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder',type=Path)
    p.add_argument('source',type=Path)
    p.add_argument('key')
    p.add_argument('--starts',type=int,default=8)
    a=p.parse_args()
    domain,_=source_box(a.source,a.key)
    shape=read_shape(a.source,a.key)
    print(a.key,len(list(descend(shape,a.key))),'leaves')
    materialize(a.folder/a.key,a.source,a.key,domain,shape,a.starts)


def lens_shape(work,key,maxdepth):
    """Reuse only the original tree cuts and warm parameters. All numerical
    comparisons on the new branches are freshly computed."""
    from closing.search.search import decode
    label,_,path=key.partition('_');label=int(label)
    name='tighter.xz' if label in (59,60) else 'hard.xz' if label==73 else 'union.xz'
    stream,rows=decode((ROOT/'lens'/name).read_bytes(),9842)
    while True:
        j=int(stream.readline())
        pairs=[[int(t),w]for t,w in (stream.readline().split()for _ in range(14))]
        if j==label:break
        n=1
        while n:
            if stream.readline().split()==['L']:next(rows);n-=1
            else:n+=1
    require(pairs==references(label),'reference order')
    def parse():
        tag=stream.readline().split()
        if tag==['L']:return next(rows)
        require(tag[0]=='S')
        return [int(tag[1]),int(tag[2]),parse(),parse()]
    shape=parse();anc=[]
    for bit in path:
        require(isinstance(shape,list),'path below lens leaf')
        anc.append([shape[0],shape[1],int(bit)])
        shape=shape[2+int(bit)]
    def starts(branch):
        if isinstance(branch,list):
            yield from starts(branch[2]);yield from starts(branch[3])
        else:
            w=branch[2:16].astype(float)
            yield np.r_[branch[16:]/2**26,(float(branch[0])/1e5)*w/w.sum()]
    def trim(branch,node,depth):
        if isinstance(branch,list)and depth<maxdepth:
            return [branch[0],branch[1],trim(branch[2],node+'0',depth+1),trim(branch[3],node+'1',depth+1)]
        data=list(starts(branch))
        indices=np.linspace(0,len(data)-1,min(len(data),8),dtype=int)
        mean_start([data[i]for i in indices]).tofile(work/'seeds'/(node+'.raw'))
        return None
    return trim(shape,key,0),anc
