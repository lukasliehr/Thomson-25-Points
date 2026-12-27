"""Numerical preprocessing only. Replace promising interior nodes by provisional leaves."""
from pathlib import Path
import sys
import shutil

def prune(source,dest,log,root,threshold):
    dest.mkdir(exist_ok=True,parents=True)
    scores={}
    for line in log.read_text().splitlines():
        p=line.split()
        if p and p[0].startswith(root):scores[p[0]]=float(p[1])
    leaves=[]
    def visit(name):
        score=scores[name]
        shutil.copyfile(source/(name+'.raw'),dest/(name+'.raw'))
        path=source/(name+'.node')
        if score>=threshold or path.read_text().startswith('L'):
            (dest/(name+'.node')).write_text(f'L {score:.11f}\n')
            leaves.append((name,score))
        else:
            shutil.copyfile(path,dest/(name+'.node'))
            visit(name+'0')
            visit(name+'1')
    visit(root)
    return leaves
    
if __name__=='__main__':
    source,dest,log,root,v=sys.argv[1:]
    for name,value in prune(Path(source),Path(dest),Path(log),root,float(v)):
        print(name,value)
