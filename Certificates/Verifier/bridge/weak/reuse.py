"""Reprice certificates from a larger ball for a smaller one. Search only.

The radius multiplier is multiplied by the ratio of squared radii.
This keeps its quartic contribution and releases a PSD quadratic.
Minimize the free weak block by a new Schur complement. Every export
is reassembled and checked by proof.py from the saved dyadic entries.
"""
from sweep import *


def shrink(source, dest, new, r, cap, nu, st):
    a=cap/r
    M=old.assemble(tilted(source,nu,r),*cert(st))
    M[1:48,1:48]+=(1-a*a)*UNIT**2*st[1]
    M.flat[::T+1]-=1.5e-7
    B=M[np.ix_(STIFF,I)]
    C=M[np.ix_(STIFF,STIFF)]
    H=B.T@solve(C,B,assume_a='pos')
    X=st[0].copy()
    X[np.ix_(I,I)]=(H*.5+H.T*.5+1.5e-7*np.eye(36))/np.outer(old.SCALE[I],old.SCALE[I])
    cand=[X,st[1]*(a*a),st[2]]
    p=prove(dest,cap,cand,nu)
    if new:np.savez(new,M=X,G=cand[1],mu=cand[2],nu=nu)
    return p


def reprice(l,cap,r,name='near',src='full',limit=0):
    start=time.time()
    olddir=WORK/f'{l}_{src}'
    files=sorted(olddir.glob('q*.npz'))
    if limit:files=files[:limit]
    d=WORK/f'{l}_{name}'
    d.mkdir(exist_ok=True)
    assert 500<=cap<r and not list(d.glob('q*.npz'))
    s=make_shell(l,r)
    t=make_shell(l,cap)
    w=np.load(olddir/'sample.npz')['w']
    R=cap*.001
    w*=np.minimum(1,R/np.linalg.norm(w,axis=1))[:,None]
    signs=rotations(l)
    allpoints=np.vstack([w@z.T for z in signs])/R
    def build(i,path=None):
        state,nu=loadfile(files[i])
        return shrink(s,t,path,r,cap,nu,state)
    values=[]
    keep=[]
    for i,fn in enumerate(files):
        try:p=build(i)
        except Exception as e:
            print('ignored',i,str(e)[:100],flush=True)
            continue
        val=polvalue(p,allpoints).reshape(-1,len(w)).max(0)
        values.append(val)
        keep.append(i)
        if i%20==0:print('prepared',l,i,'/',len(files),round(time.time()-start,1),flush=True)
    a=np.stack(values)
    # Greedy sample cover favors broad margins. This step may omit necessary
    # matrices. A failed exhaustive cover will then give us new target points.
    level=np.minimum(.0018,a.max(0))
    active=np.ones(len(w),bool)
    selected=[]
    while active.any():
        sites=a[:,active]
        score=(sites>=level[active]).sum(1)
        if len(selected)<2 and len(selected) in keep:
            row=keep.index(len(selected))
        else:
            row=score.argmax()
        active&=a[row]<level
        selected.append(keep[row])
    print('selected',len(selected),'of',len(files),'negative',sum(level<0),'minimum',level.min(),flush=True)
    for i,j in enumerate(selected):build(j,d/f'q{i:04d}.npz')
    np.save(d/'extra.npy',w[level<.0018])
    print('reused',selected,'seconds',round(time.time()-start,1),flush=True)


if __name__=='__main__':
    reprice(*map(int,sys.argv[1:4]),*sys.argv[4:])
