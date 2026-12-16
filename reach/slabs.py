"""Replay the two interpolating stationary bounds on the 430 segment."""
from preflight import run
from source import A,tube


def verify(label):
    P,T,V,M,K=run(label)
    args=tube.quadratic_rows(P,T,V,V*(K/A('.14')),True)
    tube.square_test(*args,M,False,K)
    tube.tick("Verified projection slab "+str(label))


if __name__=="__main__":
    for label in [4,6]:
        verify(label)
    print("Stationary minimizer test passed on the entire 430 segment tube of radius 0.081.")
