"""Pack candidate witnesses. The independent replay checks all coefficients."""
from pathlib import Path
import sys
import numpy as np

def witness(path):
    x=np.fromfile(path,dtype='<f8')
    assert len(x)==13*25*16+25+69*29
    assert np.isfinite(x).all() and np.max(np.abs(x))<2
    m=x[5225:].reshape(69,29)
    assert m[:,:15].min()>=0
    return np.rint(x*(1<<26)).astype('<i4').tobytes()

def pack(dir,name,force=0):
    v=(dir/(name+'.node')).read_text().split()
    if v[0]=='L':
        eps=force or max(4,min(400,int((float(v[1])-.0017)*9300)))
        return ('L %d\n'%eps).encode()+witness(dir/(name+'.raw'))
    if v[0]!='S':raise ValueError(v[0])
    return ('S %s %s\n'%(v[1],v[2])).encode()+pack(dir,name+'0',force)+pack(dir,name+'1',force)

def assemble(directory,ids,force=0):
    return ('%d\n'%len(ids)).encode()+b''.join(('%d\n'%i).encode()+pack(directory,str(i)+'_',force) for i in ids)

if __name__=='__main__':
    Path(sys.argv[2]).write_bytes(assemble(Path(sys.argv[1]),[int(i) for i in sys.argv[3:]]))
