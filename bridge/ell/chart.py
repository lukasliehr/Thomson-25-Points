"""Directed trials for a unit ball of 37 coordinates and five omitted labels."""

from functools import lru_cache
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))

from bridge.ell.check import words, triples, representatives, require, UPPER
from bridge.rank.check import (A, ALL, MU, Mat, axes, columns, domains, dot,
                               polar, projection)
from bridge.rank.box import vector, orthogonal
from lens.union import points
from lens.filter import frame, gram_conditions
from center.omitbox import square

L = A('4.35')
C = A('1.925')
INFLATE = A('1.024')


def scalar_bounds():
    """Compare the new retained form to the form for any four omissions."""
    a = (MU - A('.1934') - A('.86')).sqrt()
    n = A(5).sqrt()
    e = A('.055')
    lower = MU.sqrt()*a
    require(lower > n*(n+e), 'retained block')
    t = (n+e)*A('.99')/(2*lower-n*(n+e))
    r = ((A('.274')+A('.817')*A('.86'))**2 + A('.86')**2/3).sqrt()/(MU.sqrt()+a)
    b = (2*MU/3).sqrt()/2
    delta = r+b*t*t
    ratio = (2/n)*(1-(1+(n-2)*e)/(2*lower-4-2*e))
    require(0 < ratio < 1 and
            1+4*delta*b*t*t*(1-ratio*ratio) < INFLATE, 'five omissions')
    for k,target in [(59,'.650'),(60,'.677'),(0,'.778')]:
        h = [A(x)/1000 for x in ALL[k][-6:-1]]
        product = A(1)
        for radius,power in zip(h,(3,5,10,10,9)):
            product *= radius**power
        upper = INFLATE.sqrt() * product**(A(1)/37)
        require(upper < A(target) and h[-1]*INFLATE.sqrt() < 1, 'profile')
        print('Profile',k,'geometric mean at most',upper)


def cross(x,y):
    return [x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3)]


def chord(x,y):
    r2 = 2-2*dot(x,y)
    require(r2>0,'nonpositive chord')
    return r2.sqrt()


@lru_cache(None)
def orientations(k):
    return {(i,ord(a)-97,ord(row[(j+1)%len(row)])-97)
            for i,row in enumerate(words()[k].split(','))
            for j,a in enumerate(row)}


def enclose(k, Y, matching, proposals):
    """Y has 20 retained interval rows, proposals are five trial directions.

    All labels are in the map order. The normalization gives actual unit trials.
    Failure is inconclusive, never an exclusion.
    """
    P = {m:[v/dot(row,row).sqrt() for v in row] for m,row in proposals.items()}
    require(set(P)=={m for _,_,m in matching} and
            len(Y)==20 and set(P)|set(Y)==set(range(25)), 'partition')
    X = {**Y, **P}
    faces = orientations(k)
    a,b,c = next(f for f in faces if all(i in Y for i in f))
    sign = dot(cross(Y[a],Y[b]),Y[c])
    require(abs(sign)>0,'orientation unresolved')

    T = {}
    for i in range(25):
        for j in range(i):
            T[i,j] = T[j,i] = chord(X[i],X[j])

    def load(i):
        return [sum(X[j][t]/T[i,j]**3 for j in X if i!=j) for t in range(3)]

    score = A(0)
    error = A(0)
    for i,j,m in matching:
        a,b = Y[i],Y[j]
        r,t,h = T[i,m],T[j,m],T[i,j]
        require(A('.5838') <= r <= A('1.168') and
                A('.5838') <= t <= A('1.168') and
                A('.5838') <= h <= A('1.168'), 'near chords')
        n = cross(a,b)
        area = dot(n,P[m])
        require((area*sign if (i,j,m) in faces else -area*sign)>0,'side')
        require(abs(area)*A('1.168') >= A('.812')*r*t*h,'support guard')
        for q in P:
            for d in (T[i,q],T[j,q]):
                if q==m:
                    score += (A(5)/8)*square(max(A(0),(1-1/(L*d**4)).upper()))
                else:
                    require(d>=A('.925'),'cross chord')
                    score += (A(10)/21)*square(C/(L*d**4))

        # In the two parallel tangent frames, divide the force difference
        # by kappa(h)*sqrt(h). Either strip is valid on a breakpoint.
        y,z = load(i),load(j)
        u = dot(a,b)
        h2 = square(h)*(1-square(h)/4)
        scale = A('1.43') if h>A('.8') else A('1.30') if h>A('.63') else A('1.27')
        f = u*dot(a,y)-dot(b,y)-dot(a,z)+u*dot(b,z)
        g = dot(n,y)-dot(n,z)
        error += (square(f)+square(g))/(h2*scale*scale*h)

    require(score<1,'trial score')
    cap = A(UPPER[k])/10000
    bound = (error.abs_upper()/(L*L*(1-cap.sqrt())*
             (1-score.abs_upper().sqrt()))).sqrt().upper()
    require(bound.is_finite(),'residual')
    dots = {}
    for i in range(25):
        for j in range(i):
            delta = A(int(i in P)+int(j in P)).sqrt()*bound
            dots[j,i] = dot(X[i],X[j]) + A(0,delta.upper())
    return bound,dots


class Chart:
    """One leaf and one permitted set of five oriented receiver triangles."""

    def __init__(self,task,index):
        row,raw = task
        self.row = row
        k = self.k = row['map']
        self.matching = list(triples(k))[index][1]
        omitted = {m for _,_,m in self.matching}
        self.keep = K = sorted(set(range(25))-omitted)
        B,s,_,kept,d,_ = polar(*projection(row,raw))
        require(d<A('.99'),'polar radius')
        fields = columns(B,s)
        self.B = Mat([[B[i,j] for j in range(3)] for i in K])
        self.P = Mat([[B[i,j]/s[i] for j in range(3)] for i in K])
        shape = Mat([[kept[i,j] for j in K] for i in K])*INFLATE
        rot = Mat([[fields[3*i+a,j] for j in range(3)] for i in K for a in range(3)])
        self.embed,self.encode = axes(self.B,rot,shape,3,embedding=True)
        require(self.embed.nrows()==60 and self.embed.ncols()==37,'dimension')

    def trial(self,label,perm='abcdefghijklmnopqrstuvwxy'):
        """A reference-aligned trial box centre and five omitted proposals."""
        P = points(label)[0].tolist()
        M = Mat([P[ord(c)-97] for c in perm])
        R = Mat([M.tolist()[i] for i in self.keep])
        O = orthogonal(R.transpose()*self.B)
        u = self.encode*vector(R*O)
        X = (M*O).tolist()
        return u.entries(),{m:X[m] for _,_,m in self.matching}

    def retained(self,box):
        w = (self.embed*Mat([[x] for x in box])).entries()
        Y = {}
        for j,(i,p) in enumerate(zip(self.keep,self.P.tolist())):
            t = w[3*j:3*j+3]
            d = sum(square(v) for v in t)
            require(d<1,'radial branch')
            Y[i] = [(1-d).sqrt()*x+v for x,v in zip(p,t)]
        return Y

    def test(self,box,proposals):
        """One-sided test in unit-ball coordinates at this matching."""
        require(len(box)==37,'box dimension')
        if sum(square(z) for z in box)>1:
            return 'outside unit ball'
        try:
            Y = self.retained(box)
            _,dots = enclose(self.k,Y,self.matching,proposals)
            perm = frame()[self.k]
            common = {tuple(sorted((perm[i],perm[j]))):v for (i,j),v in dots.items()}
            return gram_conditions(self.row,common)
        except (ValueError, ArithmeticError, ZeroDivisionError):
            return 'open'


def examples():
    # A numerical proposal is used only to set the centre of a trial box.
    targets = {60:[0,1],59:[429],1320:[6066]}
    for task in domains():
        k = task[0]['map']
        if k not in targets:
            continue
        for label in targets.pop(k):
            for j,_ in enumerate(representatives(k)):
                chart = Chart(task,j)
                u,T = chart.trial(label)
                if not sum(square(z) for z in u)<1:
                    continue
                box = [z.mid()+A(0,A('1e-8').upper()) for z in u]
                result = chart.test(box,T)
                if result!='open':
                    print('Trial',label,'matching',j,'result',result)
                    break
            else:
                raise ArithmeticError(('open example',label))
    require(not targets,'trial maps')


if __name__ == '__main__':
    scalar_bounds()
    examples()
