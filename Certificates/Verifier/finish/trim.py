"""Optional witness simplifications. No claim is made about the quality of
the approximation. The full inequality must pass on the returned integers.
"""
import numpy as np


def integer(x,bits):
    return np.rint(x*2.**bits).astype('<i8')


def round_at(d,bits,target):
    lost=bits-target
    assert lost>=0
    return ((d+(1<<lost)//2)>>lost)<<lost


def compact(data,r,e,raw,fixed,ang,level=1):
    assert r>=16 and e>=20 and 1<=level<=3
    # An orthogonal change of columns before rounding leaves the Gram matrix
    # unchanged. Thin singular components are often dispensable.
    n=len(data)
    m=4+raw
    x=data[:,4:7804].reshape(n,13,25,24)*2.**-r
    u,s,_=np.linalg.svd(x,full_matrices=False)
    u*=np.where(u[:,:,0,:]<0,-s,s)[:,:,None,:]
    keep=np.minimum(r,np.maximum(10,np.ceil(np.log2(np.maximum(s,.001)))+16-level)).astype(int)
    keep[:,:,0]=r
    y=integer(u,r)
    delta=r-keep[:,:,None,:]
    y=((y+(1<<delta)//2)>>delta)<<delta
    y*=s[:,:,None,:]>.0008*level
    data[:,4:7804]=y.reshape(n,7800)
    # The eight weights are nonnegative. Only active terms need their axes.
    geom=data[:,m+14:fixed-69].copy().reshape(n,69,21)
    geom[:,:,13:]=round_at(geom[:,:,13:],e,20-level)
    geom[:,:,:13]=round_at(geom[:,:,:13],e,15-level)
    tr=geom[:,:,8:11]
    # Inward axis rounding after the other geometry changes.
    src=data[:,m+14:fixed-69].copy().reshape(n,69,21)[:,:,8:11]
    step=1<<(e-14+level)
    tr[:]=np.sign(src)*(np.abs(src)//step)*step
    geom*=geom[:,:,13:].any(axis=2)[:,:,None]
    data[:,m+14:fixed-69]=geom.reshape(n,-1)
    data[:,fixed-69:fixed]=round_at(data[:,fixed-69:fixed],e,17-level)
    lines=data[:,fixed:].copy().reshape(n,-1,ang)
    lines[:,:,1:]=round_at(lines[:,:,1:],e,21-level)
    # Keep the total constant close to zero by changing one offset.
    delta=-np.rint(lines[:,:,1:26].sum(axis=2)*(2*np.pi)).astype('<i8')-lines[:,:,-46:].sum(axis=2)
    ii,jj=np.indices(lines.shape[:2])
    lines[ii,jj,ang-46+lines[:,:,0]]+=delta
    data[:,fixed:]=lines.reshape(n,-1)
    return data
