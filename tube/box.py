"""Aggregate stopping test, including transfer across missing diagonals."""
from centers import read,A,dot,require
from kernel import vertices,pairs
from pathlib import Path
from functools import lru_cache

HERE=Path(__file__).resolve().parent
MATCH={
    8400:(429,[12,13,4,11,20,21,22,14,5,0,3,10,19,24,23,15,7,6,1,2,9,18,17,16,8]),
    427:(6066,[15,22,14,6,7,16,23,24,21,13,5,0,1,8,17,18,19,20,12,4,3,2,9,10,11]),
}

@lru_cache(maxsize=4)
def target(label):
    P,_,_,_,E=read(label)
    return {(i,j):dot(P[i],P[j]) for i,j in E}


def upper(dots,label,perm=None):
    """Compare upper bounds on dot errors, with perm mapping reference to current."""
    if perm is None:
        perm=list(vertices)
    require(sorted(perm)==list(vertices))
    def error(i,j,c):
        pair=tuple(sorted((perm[i],perm[j])))
        return (dots[pair]-c).abs_upper()**2
    return sum(error(i,j,c) for (i,j),c in target(label).items())


def accepts(dots,label,perm=None):
    return upper(dots,label,perm)<=A('.01')


def graph(tag):
    word=dict(l.split() for l in (HERE.parent/'graphs/fullerenes.txt').read_text().splitlines())[str(tag)]
    adj=[[ord(c)-97 for c in r] for r in word.split(',')]
    E=sorted((i,j) for i in vertices for j in adj[i] if j>i)
    require(len(E)==69)
    return adj,E


def complete(tag,chords):
    """Infer opposite diagonals using the current triangulation and origin inside."""
    adj,E=graph(tag)
    dots={e:1-chords[e]**2/2 for e in E}
    def t(i,j):
        return dots[tuple(sorted((i,j)))]
    for i,j in E:
        p=adj[i].index(j)
        k,l=sorted([adj[i][p-1],adj[i][(p+1)%len(adj[i])]])
        if (k,l) in dots:
            continue
        u=t(i,j)
        v,b=t(i,k),t(j,k)
        w,d=t(i,l),t(j,l)
        g=1-u*u
        if not g>0:
            continue
        a,e=b-u*v,d-u*w
        # The third vertices are on opposite sides in a spherical triangulation.
        s,h=g*(1-v*v)-a*a,g*(1-w*w)-e*e
        if s>0 and h>0:
            dots[k,l]=v*w+(a*e-(s*h).sqrt())/g
    return dots


def witness(tag):
    from kernel import cross
    adj,E=graph(tag)
    P=[]
    for row in (HERE/f"{tag}.txt").read_text().splitlines():
        a,b=map(int,row.split())
        m=10**10
        h=A(2*m)/(m*m+a*a+b*b)
        P.append([m*h-1,a*h,b*h])
    require(len(P)==25)
    tri=set()
    for i,nb in enumerate(adj):
        for j,k in zip(nb,nb[1:]+nb[:1]):
            face=tuple(sorted((i,j,k)))
            if face in tri:
                continue
            tri.add(face)
            a,b,c=[P[v] for v in face]
            def diff(x,y): return [u-v for u,v in zip(x,y)]
            n=cross(diff(b,a),diff(c,a))
            if dot(n,a)<0:
                n=[-u for u in n]
            require(dot(n,a)>0)
            require(all(dot(n,diff(a,P[v]))>0 for v in vertices if v not in face))
    require(len(tri)==46)
    dots={e:dot(P[e[0]],P[e[1]]) for e in pairs}
    chords={e:(2-2*dots[e]).sqrt() for e in pairs}
    energy=sum(1/x for x in chords.values())
    label,perm=MATCH[tag]
    print(tag,"energy",energy,"direct error bound",upper(dots,label,perm),flush=True)
    radius=A('.001' if tag==8400 else '.0045')
    box={e:chords[e]+A(0,radius) for e in E}
    full=complete(tag,box)
    require(accepts(full,label,perm))
    actual=set(E)
    wanted={tuple(sorted((perm[i],perm[j]))) for i,j in target(label)}
    require(len(wanted-actual)==(2 if tag==8400 else 3))
    print(tag,"certified radius",radius,"box error bound",upper(full,label,perm),flush=True)


def overlap():
    p,q=target(0),target(1)
    require(set(p)==set(q))
    length2=sum((p[e]-q[e])**2 for e in p)
    radius=A('.0357')
    require(A('.0348907')<length2<A('.0348908'))
    require(radius**2+length2/4<A('.01'))
    print("430 squared center separation",length2,"segment tube radius",radius,flush=True)


def segment_accepts(dots):
    """Sufficient box test for a 430 cell that may straddle the bisector."""
    p,q=target(0),target(1)
    delta={e:q[e]-p[e] for e in p}
    length2=sum(x*x for x in delta.values())
    mid={e:(p[e]+q[e])/2 for e in p}
    v={e:dots[e]-mid[e] for e in p}
    pos=sum(v[e]*delta[e] for e in p)
    # Minimum of the two squared distances bounds every realization in the box.
    nearest=sum(x.abs_upper()**2 for x in v.values())+length2/4-pos.abs_lower()
    return nearest<=A('.01')


if __name__=="__main__":
    overlap()
    p,q=target(0),target(1)
    require(segment_accepts({e:(p[e]+q[e])/2+A(0,A('.004')) for e in p}))
    print("430 dot box of radius 0.004 per edge at the midpoint accepted.")
    for tag in MATCH:
        witness(tag)
