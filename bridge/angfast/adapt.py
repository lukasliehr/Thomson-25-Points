"""Insert the optional face-price layers into the unmodified AVX-512 search engine."""
from pathlib import Path
import argparse

ROOT = Path(__file__).resolve().parents[2]


def apply(src, diag=True, angular=True):
    """Expand closing/search/fine.h into a disposable header. Use -I. when compiling."""
    def edit(old, new, n=1):
        nonlocal src
        if src.count(old) != n:
            raise ValueError(f'expected {n} occurrences of {old!r}, found {src.count(old)}')
        src = src.replace(old, new)

    def hooks(fmt, extra='', indent='        '):
        lines = []
        if diag:
            lines += [indent+fmt] if fmt else []
        if angular:
            lines += [indent+extra] if extra else []
        return '\n'.join(lines)

    flags = ('#define DIAG\n' if diag else '') + ('#define ANGULAR\n' if angular else '')
    edit('#pragma once', '#pragma once\n'+flags)
    edit('#include "../../cells/graph.h"', '#include "cells/graph.h"')
    edit('static constexpr double LIM = .607;', '''#ifdef N25_SUPPORT
    static constexpr double LIM = .584;
#else
    static constexpr double LIM = .607;
#endif''')
    # A rejected line search must not become the next warm start.
    edit('            Secant& h = hist[head];', '''            if (!(w <= v + 1e-9)) {
                used=0; unit=std::max(1e-12,unit*.1);
                continue;
            }
            Secant& h = hist[head];''')
    edit('D = DB + NB, DP =', 'DX = DB + NB, NZ = 16, DA = DX' +
         (' + E * NZ' if diag else '') + ', D = DA' + (' + ANG_PARAMS' if angular else '') + ', DP =')
    if angular:
        edit('constexpr int DY =', '#include "bridge/angfast/config.h"\nconstexpr int DY =')
    edit('        float f[3][W];', '        float f[3][W];\n'+
         hooks('alignas(64) float diag[3][16];','alignas(64) float ang[ANG_PAD], angY[9];'))
    edit('    mt19937 noise{1};','    mt19937 noise{1};\n'+
         hooks('#include "bridge/diagfast/diag.h"', '#include "bridge/angfast/angle.h"',''))
    edit('        return true;\n    }\n\n    void region', '''        for (int u = DX; u < D; ++u) scale[u] = 1.;
        return true;
    }

    void region''')
    edit('        for (int u = 0; u < D; u++) x[u] /= scale[u];',
         hooks('diagLoad();','angLoad();')+'\n        for (int u = 0; u < D; u++) x[u] /= scale[u];')
    edit('    }\n    double constant() const {',
         hooks('diagUnpack(v);','angUnpack(v);')+'\n    }\n    double constant() const {')
    edit('        copy(beta, beta + NB, par.beta);','        copy(beta, beta + NB, par.beta);\n'+
         hooks('diagStore();','angStore();'))

    edit('static F16 triangle(const F16* y, const F16* q, const F16* m, F16& room) {',
         'F16 triangle(int f, const F16* y, const F16* q, const F16* m, F16& room) const {')
    edit('        return q[0] + q[1] + q[2] + m[0] * angle(u, b * c * (all(4) - a)) + m[1] * angle(v, a * c * (all(4) - b)) + m[2] * angle(w, a * b * (all(4) - c));',
         '''        F16 signed0 = angle(u, b * c * (all(4) - a)), signed1 = angle(v, a * c * (all(4) - b)), signed2 = angle(w, a * b * (all(4) - c));
        F16 value = q[0] + q[1] + q[2] + m[0] * signed0 + m[1] * signed1 + m[2] * signed2;
''' + hooks('value += diagVector(f, y);','if(angActive) value += angVector(f,y,signed0,signed1,signed2);')+'\n        return value;')
    edit('static void refine(const Lines& A, Top& t, float least) {',
         'void refine(int f, const Lines& A, Top& t, float least) const {')
    edit('triangle(s, q, m, room)', 'triangle(f, s, q, m, room)',2)
    edit('refine(A, t, least);','refine(f, A, t, least);')
    edit('        return u;\n    }\n\n    // Local maxima',
         hooks('u += diagExact(f, y);','if(angActive) u += angExact(f,y,s);')+'\n        return u;\n    }\n\n    // Local maxima')
    edit('            const Geometry& Q = geo[g];', '''            const Geometry& Q = geo[g];
            alignas(64) float sidegrid[32];
            for(int k=0;k<32;k++)sidegrid[k]=float(side(max(grid[g][k],0)));''')
    edit('                        _mm512_store_ps(cube.v[i + 1][j + 1] + h,',
         '''                        const F16 y[3] = {all(sidegrid[i]), all(sidegrid[j]), _mm512_load_ps(sidegrid+h)};
''' +hooks('v += diagVector(f, y);','if(angActive) v += angGrid(f,g,i,j,h,y,Q);',' '*24)+
         '\n                        _mm512_store_ps(cube.v[i + 1][j + 1] + h,')
    edit('        sel[f].push_back(z);',
         hooks('diagSample(f,z);','if(angActive) angSample(f,z);')+'\n        sel[f].push_back(z);')
    edit('        const int grids = quick ?', hooks('', 'if(angActive) angRefresh(quick);')+'\n        const int grids = quick ?')
    edit('            if (best < -1e200) return 100;', '''#ifdef N25_SAMPLES
            if(!quick)for(const auto& samp:sel[f])best=max(best,exact(f,samp.y));
#endif
            if (best < -1e200) return 100;''')
    edit('                top = max(top, u[i]);',hooks('u[i] += diagFace(f,s);',
         'if(angActive) u[i] += angFace(f,s);',' '*16)+'\n                top = max(top, u[i]);')
    edit('                const Sample& s = sel[f][i];\n                for (int j = 0; j < 3; j++) {',
         '                const Sample& s = sel[f][i];\n'+hooks('diagFaceGrad(f,s,w);',
         'if(angActive) angFaceGrad(f,s,w);',' '*16)+'\n                for (int j = 0; j < 3; j++) {')
    if diag:
        edit('                _mm512_store_ps(u + j, v);','                v += diagGrid(e,j);\n                _mm512_store_ps(u + j, v);')
        edit('                return v;\n            };\n            double v = value(b);',
             '                return v + diagNon(e,j);\n            };\n            double v = value(b);')
        edit('            for (int j = 0; j < 64; j++) base[e][j] = u[j] - top0[e];',
             '            for (int j = 0; j < 64; j++) base[e][j] = u[j] - top0[e];\n            diagCentre(e);')
        edit('            const float top = _mm512_reduce_max_ps','            diagNonEval(e,u);\n            const float top = _mm512_reduce_max_ps')
        edit('            for (int l = 0; l < L; l++)\n                gn[e][l] =',
             '            diagNonGrad(e,w);\n            for (int l = 0; l < L; l++)\n                gn[e][l] =')
    if angular:
        edit('for (int k = DB; k < D; k++) trial', 'for (int k = DB; k < DA + ANG_COUNT; k++) trial')
        edit('            for (int i = 0; i < n; i++) {\n                const double w = u[i] / z;', '            if(angTrace) angRecord(f,u,n,z);\n            for (int i = 0; i < n; i++) {\n                const double w = u[i] / z;')
    edit('        if (prox > 0)', hooks('diagFinish(v,g);','angFinish(v,g);')+'\n        if (prox > 0)')
    return src


def header(path,diag=False,angular=True):
    src=(ROOT/'closing/search/fine.h').read_text()
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(apply(src,diag=diag,angular=angular))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('out',type=Path)
    p.add_argument('--diag',action='store_true')
    p.add_argument('--no-angular',action='store_true')
    a=p.parse_args()
    header(a.out,a.diag,not a.no_angular)
