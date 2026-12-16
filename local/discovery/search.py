"""Numerical discovery only. No imports from the proof checker."""
import numpy as np
from scipy.optimize import minimize

n = 25
def energy(v):
    x = v.reshape(n,3)
    r = np.linalg.norm(x, axis=1, keepdims=True)
    y = x/r
    d = y[:,None,:]-y[None,:,:]
    d2 = np.sum(d*d,axis=2)
    np.fill_diagonal(d2, np.inf)
    h = 1/np.sqrt(d2)
    g = -np.einsum("ijk,ij->ik",d,h**3)
    g -= y*np.sum(g*y,axis=1,keepdims=True)
    return 0.5*h.sum(), (g/r).ravel()
def optimize(x):
    e = minimize(energy,x.ravel(),jac=True,method='BFGS',options=dict(gtol=1.e-10))
    x = e.x.reshape(n,3)
    x /= np.linalg.norm(x,axis=1,keepdims=True)
    return e.fun,x
if __name__ == '__main__':
    rng=np.random.default_rng(42)
    best=np.inf
    for _ in range(10):
        E, x = optimize(rng.normal(size=(25,3)))
        print(E)
        if E<best: best,X=E,x
    print('best',best)
    print("The 25 rows below use the order from the winning seed.")
    for row in X:
        print(*(f"{v:.17f}" for v in row))
