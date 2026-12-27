"""Diagnostic adaptive sweep. Accept only final exported replays."""
from pathlib import Path
import sys
import subprocess
import numpy as np
from sweep import List, WORK
import time


def cycles(l,cap,tag,k,jobs):
    previous=0
    for it in range(k):
        start=time.time()
        x=List(l,cap,tag)
        print('iteration',it,'size',len(x.raw),'prep',round(time.time()-start,1),flush=True)
        width=.0015 if it==0 else .00065 if it==1 else .00024
        z=x.cover(jobs,width)
        if z is None:
            print('DIAGNOSTIC COMPLETE',l,cap,tag,len(x.raw),flush=True)
            return
        x.seek(z)
        if previous==len(x.raw):
            print('stalled',l,cap,it,flush=True)
            return
        previous=len(x.raw)
        subprocess.run([sys.executable,'-B',Path(__file__).with_name('adaptive.py'),str(l),str(cap),tag,'26'],check=True)

if __name__=='__main__':cycles(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]),int(sys.argv[5]))
