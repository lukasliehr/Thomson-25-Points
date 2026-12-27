"""Exploratory LP fitting for a general degree-four comparison."""
from run import *
from wide.search.majorants import boundary, directions
from scipy.optimize import linprog

SCALE=.08

def basis(u):
    x,y,v,t=(np.column_stack((u[:,2:]-u[:,:2],u[:,2:]+u[:,:2]))/SCALE).T
    return np.column_stack((np.ones(len(u)), x,
                            x*x,y*y,v*v,t*t,
                            x**3,x*y*y,x*v*v,x*t*t,y*v*t,
                            x**4,x*x*y*y,y**4,v**4,v*v*t*t,t**4,
                            x*x*v*v,x*x*t*t,y*y*v*v,y*y*t*t,x*y*v*t))

def load(l,cap=620):
    m=model(l,cap)
    z=np.load(WORK/f"val{l}_{cap}.npy")
    return m,z
