"""Reproducible search path for the .610 windows. Training choices are not proof inputs."""
import sys
import time
import numpy as np
from run import WORK, data
from learn import train
from diagnose import report
import game, refit, secure

def run(l,epochs=21):
    t0=time.time()
    print("label",l,flush=True)
    if not (WORK/f"val{l}_620.npy").exists():
        data(l,620,True)
    if not (WORK/f"lp{l}_620_0.2_0.0.npy").exists():
        train(l,620,.2,1)
    for code in ('0','0.2_0.0','1'):
        if not (WORK/f"reps{l}_620_{code}.npy").exists():
            report(l,620,code)
    if not (WORK/f"game{l}_{epochs-1}.npz").exists():
        game.run(l,620,0.,.024,epochs=epochs,prefix=f"game{l}")
    code=f"{l}_{epochs-1}"
    if not (WORK/f"ref{code}.npy").exists():
        refit.run(code,l=l,jobs=1)
    secure.run(l,610,f"ref{code}",jobs=1,compile_first=True)
    print("finished",l,"time",time.time()-t0,flush=True)
if __name__=="__main__":
    for l in map(int,sys.argv[1:]):run(l)
