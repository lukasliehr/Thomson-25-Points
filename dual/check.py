"""Recompute the rigorous six-face improvement for the 430 graph."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys
import os
HERE=Path(__file__).resolve().parent
if __name__=='__main__':
    if sys.byteorder!='little':
        raise RuntimeError("The fixed record uses little-endian integers")
    with TemporaryDirectory(dir=HERE) as folder:
        prog=Path(folder)/"price"
        subprocess.run([os.environ.get("CXX","g++"),"-std=c++20","-O3","-march=native",str(HERE/"price.cpp"),"-o",prog],cwd=HERE,check=True)
        a,b,d,_=subprocess.check_output([prog],cwd=HERE,text=True).split()
        if int(a)-int(b)!=int(d) or int(d)*10**6<=8158*(1<<42):
            raise ArithmeticError("insufficient gain")
        print(f"High 60, vertex 2. Independent price >= {a}/2^42, calibrated price <= {b}/2^42.")
        print(f"Strict improvement > 0.008158 ({d}/2^42).")
