"""Interval projection cover for the convex hull of all three dot vectors."""
from plane import plane, fields, A, require
from collections import Counter


def certify(radius=A('.053')):
    _,_,_,L,u,v=plane()
    require(0<radius<A('.061') and A('.186')<L<A('.187'))
    require(A('-.043')<u<0 and 0<v<A('.256'))
    stations=[fields(i)[:5] for i in range(6)]
    K=A('.118')
    d=A('1.94')*K
    err=[A(b)*K**2+A('.31')*d**3+A('.24')*d**4 for b in ['.321','.388']]
    floor=A('243.812760299')
    normals=[(0,-1),(-v,u),(v,L-u)]
    normals += [(a,b) for a in range(-4,5) for b in range(-4,5) if abs(a)==4 or abs(b)==4]
    supports=[]
    for a,b in normals:
        r=(A(a)**2+A(b)**2).sqrt()
        h=max(A(0),(a*L).upper(),(a*u+b*v).upper())
        supports.append((a/r,b/r,h/r))

    def test(x,y):
        lower=max([A(0)]+[(a*x+b*y-h).lower() for a,b,h in supports])
        tail2=radius**2-lower**2
        if tail2<0:
            return 'outside'
        if x.abs_upper()**2+y.abs_upper()**2+tail2<A('.010'):
            return 'candidate'
        if (x-L).abs_upper()**2+y.abs_upper()**2+tail2<A('.010'):
            return '9050'
        end=max(A(0),(-x).upper(),(x-L).upper())
        if end**2+y.abs_upper()**2+tail2<A('.081')**2:
            return 'segment'
        if (x-u).abs_upper()**2+(y-v).abs_upper()**2+tail2<A('.08')**2:
            return '429'
        for i,(E,center,height,w,beta) in enumerate(stations):
            delta=[a-c for a,c in zip([x,y],center)]
            far=sum(a.abs_upper()**2 for a in delta)+(tail2.abs_upper().sqrt()+height)**2
            if not far<A('.010'):
                continue
            bound=E-A('.8e-10')*d
            for z,e,m in zip(delta,err,w):
                t=z+A(0,e.abs_upper())
                bound+=min((A('.8')*m*a-beta*a*a/2).lower() for a in (t.lower(),t.upper()))
            if bound>floor:
                return f'station {i}'
        return None

    stats=Counter()
    def visit(a,b,c,d,depth):
        x,y=a.union(b),c.union(d)
        result=test(x,y)
        if result is not None:
            stats[result]+=1
            return
        require(depth<40,f"uncovered cell {x} {y}")
        if depth%2==0:
            m=(a+b)/2
            visit(a,m,c,d,depth+1)
            visit(m,b,c,d,depth+1)
        else:
            m=(c+d)/2
            visit(a,b,c,m,depth+1)
            visit(a,b,m,d,depth+1)
    visit(A('-.11'),A('.255'),A('-.065'),A('.325'),0)
    print("Triangle vertices (0,0),",L,0,"and",u,v)
    print("Covered radius",radius)
    print("Total leaves",sum(stats.values()),sorted(stats.items()))


if __name__=="__main__":
    certify()
