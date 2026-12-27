"""Refit the whole small tree with shared price shapes. In FRESH=1 mode choose new cuts."""
from pathlib import Path
import argparse, os, subprocess
from bench import build
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder',type=Path)
    p.add_argument('keys',nargs='+')
    p.add_argument('--tag',default='warm')
    p.add_argument('--build',action='store_true')
    p.add_argument('--mobile',action='store_true')
    a=p.parse_args()
    folder=a.folder.resolve()
    name='warm-mobile' if a.mobile else 'warm'
    exe=build(folder,diag=True,source='warm.cpp',name=name,extra=['-DANG_TRAIN'] if a.mobile else []) if a.build else folder/name
    for k in a.keys:
        subprocess.run([exe,folder/k,a.tag],check=True)
