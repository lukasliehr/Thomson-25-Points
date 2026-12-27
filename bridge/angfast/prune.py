"""Rescore warm internal nodes and compare the resulting number of terminal boxes."""
from pathlib import Path
import argparse, os, subprocess
from bench import build
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder',type=Path)
    p.add_argument('keys',nargs='+')
    p.add_argument('--tag',default='pruned')
    p.add_argument('--build',action='store_true')
    a=p.parse_args()
    folder=a.folder.resolve()
    exe=build(folder,diag=True,source='prune.cpp',name='prune') if a.build else folder/'prune'
    for k in a.keys:
        subprocess.run([exe,folder/k,a.tag],check=True)
