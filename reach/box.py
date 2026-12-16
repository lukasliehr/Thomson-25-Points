"""Interval stopping predicates on the 69 pair indices of catalog graph 430."""
from functools import lru_cache
from plane import plane, A, require, dot


@lru_cache(maxsize=1)
def setup():
    return plane()


def accepts(dots,*,graph430=False,extended=False):
    """Use only on a putative global minimizer. Inputs are Arb dot intervals."""
    edges,p,axes,L,u,v=setup()
    d=[dots[e]-x for e,x in zip(edges,p)]
    s,t=axes
    def test(a,b,r):
        return sum((x-a*y-b*z).abs_upper()**2 for x,y,z in zip(d,s,t))<=A(r)**2
    if test(0,0,'.1') or test(L,0,'.1') or test(u,v,'.08'):
        return True
    x=dot(d,s)
    if graph430 and test(x.mid(),0,'.054' if extended else '.042'):
        return True
    # Round two proposed convex combinations to exact dyadic coefficients.
    n=2**20
    i=max(0,min(n,round(n*float(x/L))))
    if test(i*L/n,0,'.081'):
        return True
    j=max(0,min(n,round(n*float(dot(d,t)/v))))
    i=max(0,min(n-j,round(float((n*x-j*u)/L))))
    return test((i*L+j*u)/n,j*v/n,'.053')


if __name__=="__main__":
    edges,p,(s,t),L,u,v=setup()
    def sample(a,b,r):
        return {e:x+a*y+b*z+A(0,A(r)) for e,x,y,z in zip(edges,p,s,t)}
    require(accepts(sample(L/2,0,'.0097')))
    require(accepts(sample((L+u)/3,v/3,'.0063')))
    require(accepts(sample(-1,0,'.005'),graph430=True))
    require(not accepts(sample(-1,0,'.005')))
    require(accepts(sample(-1,0,'.0064'),graph430=True,extended=True))
    require(not accepts(sample(0,0,'.2'),graph430=True))
    print("Example interval predicates passed.")
