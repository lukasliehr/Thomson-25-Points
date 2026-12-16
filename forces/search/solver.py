"""Generate a discovery-only solver from the local graph optimization code."""

import sys
from pathlib import Path

src = (Path(__file__).resolve().parents[2] / "cells" / "solve.cpp").read_text()
src = src.split("#ifndef RESEARCH_DRIVER")[0]


def sub(a, b):
    global src
    assert a in src, a
    src = src.replace(a, b)


sub("DM=DL+1,D=DM+5*E;", "DM=DL+1,DW=DM+5*E,D=DW+N*N;\nconstexpr int K=L+9;")
sub("L+1", "K+1")
sub("3*L", "3*K")
sub("L*j+l", "K*j+l")
sub("i=DM;i<D;", "i=DM;i<DW;")
sub("k=DM;k<D;", "k=DM;k<DW;")
sub(
    "p[L]=-1/a;",
    """double b=1/a,f=b*b*b;
  p[L+0]=f;p[L+1]=b;p[L+2]=x;p[L+3]=1;p[L+4]=f*f;
  p[L+5]=b*f;p[L+6]=b*b;p[L+7]=x*x;p[L+8]=a;
  p[K]=-b;""",
)
sub("l<=L;l++)p", "l<=K;l++)p")
sub("l<L;l++)w[K", "l<K;l++)w[K")
sub("w[FT-1]+=.5*y.p[L]", "w[FT-1]+=.5*y.p[K]")
sub("coef[e][L]=1;", "coef[e][K]=1;")
sub("l<L;l++)face", "l<K;l++)face")
sub("=a.p[L];for(int l=0;l<L;l++)", "=a.p[K];for(int l=0;l<K;l++)")
sub("l<L;l++)gr[e]", "l<K;l++)gr[e]")
sub("struct Solver {", '#include "fixed.h"\nstruct Solver {\n Force force;')
sub(
    "   for(int f=0;f<F;f++){\n      auto& a=G.face[f];",
    "    force.fill(coef,v);\n    for(int f=0;f<F;f++){\n      auto& a=G.face[f];",
)
sub(
    "for(int u=0;u<DY;u++)g[u]*=scale[u];",
    """for(int u=0;u<DY;u++)g[u]*=scale[u];
   force.gradient(gr,v,g);""",
)


sub("DK+1", "DL+1")
src += '\n#include "runner.h"\n'

sub(" Force force;", " Force force; bool collect=false; int samples=0; double moments[300][9]{};")
sub(
    "force.gradient(gr,v,g);",
    """force.gradient(gr,v,g);
   if(collect){samples++;for(int e=0;e<300;e++)for(int l=0;l<9;l++)moments[e][l]+=gr[e][L+l];}""",
)


Path(sys.argv[1]).write_text(src)
