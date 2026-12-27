"""Label conventions and exact chart data for the four reference tuples."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"contraction"))
import kernel
from kernel import A, Mat, S, dot, cross, references, require


def read(label):
    if label in [0,1]:
        P,T,R,D,_=kernel.central(label)
        return P,T,R,D,kernel.edges
    require(label in [429,6066])
    p,t=references(label)
    def row(x):
        return [A(a.lo,a.hi-a.lo)/S for a in x]
    P,T=list(map(row,p)),list(map(row,t))
    R=Mat([cross(P[i//2],T[i]) for i in range(50)])
    source=Path(__file__).resolve().parents[1]/"graphs/fullerenes.txt"
    word=dict(l.split() for l in source.read_text().splitlines())[str(label)]
    E=sorted((i,ord(c)-97) for i,a in enumerate(word.split(',')) for c in a if ord(c)-97>i)
    D=Mat(69,50)
    for k,(i,j) in enumerate(E):
        r=(2-2*dot(P[i],P[j])).sqrt()
        for a,b in [(i,j),(j,i)]:
            for c in [2*a,2*a+1]:
                D[k,c]=-dot(T[c],P[b])/r
    return P,T,R,D,E
