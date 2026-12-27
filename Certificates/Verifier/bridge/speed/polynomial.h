#pragma once
#include "round.h"
namespace speed {
constexpr int T=26;
constexpr int Depth=17, Unit=1<<Depth;
constexpr int grid[]={580,600,650,700,750,800,830,850,900,950,1000,1050,1100,1150,1175};
constexpr int P=std::size(grid)-1;
using Harmonics=std::array<D,13>;
struct Basis {
    D m,h;
    D p[14][T+1]{}, cost[T+1]{};
    Basis(int l,int u):m(ratio(l+u,2000)),h(ratio(u-l,2000)) {
        p[0][0]=1;
        p[1][0]=1-.5*sq(m); p[1][1]=-m*h; p[1][2]=-.5*sq(h);
        for(int i=1;i<13;i++)for(int j=0;j<=2*i+2;j++){
            D z=0;
            for(int k=max(0,j-2*i);k<=min(2,j);k++) z=z+p[1][k]*p[i][j-k];
            p[i+1][j]=((2*i+1)*z-i*p[i-1][j])/(i+1);
        }
        // -1/(m+ht) is bounded above by its odd Taylor polynomial.
        D z=-h/m;
        cost[0]=-m.inv();
        for(int j=1;j<=17;j++) cost[j]=cost[j-1]*z;
    }
};
inline const Basis& polynomial_basis(int l,int u) {
    static std::map<pair<int,int>,Basis> bases;
    return bases.try_emplace({l,u},l,u).first->second;
}

// Upper bound on an interval from its endpoint values and k >= -f''/2
// in the local parameter -1 <= t <= 1.
inline double arc(double a,double b,double k) {
    double m=max(a,b), d=add(min(a,b),-m), e=add(4*k,d);
    return e<=0 ? m : add(m,quot(mul(e,e),16*k));
}
struct Poly {
    double c[T+1], K;
    void set(D *p){
        double extra=0;
        for(int j=1;j<=T;j++){
            c[j]=p[j].h;
            if(j&1) extra=add(extra,add(p[j].h,-p[j].l));
        }
        c[0]=add(p[0].h,extra);
        // Curvature of the actual function, including the reciprocal tail.
        // Thus adjacent intervals can share endpoint upper bounds.
        K=add(-p[2].l,0x1p-65);
        for(int j=3;j<=T;j++) K=fma_u(j*(j-1)/2,p[j].mag(),K);
    }
    double at(int t) const {
        // t ranges from 0 to Unit. Fold signs into odd coefficients.
        double x=2.*t/Unit-1, s=x<0?-1.:1., z=c[T];
        x=abs(x);
        for(int j=T-1;j>=0;j-=2){
            z=fma_u(z,x,s*c[j]);
            z=fma_u(z,x,c[j-1]);
        }
        return z;
    }
};

inline void pair_poly(const Harmonics &h,const Basis& b,D *y){
    copy_n(b.cost,T+1,y);
    for(int i=1;i<=13;i++)for(int j=0;j<=2*i;j++) y[j]=y[j]+h[i-1]*b.p[i][j];
}

// Interpolate the two linear splines on a single knot interval.
// q includes the transfer. mu includes both endpoint multipliers.
struct Span {
    Poly q;
    D mu,slope,delta,range;
    int a,width;
    D h2;
    D price(int t) const {return mu+delta*(2.*t/Unit-1);}
    int point(int t) const {return a+width*t;}
    void setup(const Harmonics& harmonic,int i,int lo,int hi,const int32_t* row,D lambda,int sign){
        a=lo*Unit; width=hi-lo;
        const Basis& b=polynomial_basis(lo,hi);
        h2=.5*sq(b.h);
        auto get=[&](int k) {return row[k]*0x1p-26;};
        int j=(grid[i]-550)/50;
        auto hat=[&](int offset,int p) {return p==0||p==13?0.:get(offset+p-1);};
        auto dh=[&](int k) {return 20*(hat(k,j+1)-hat(k,j));};
        auto v=[&](int k) {return hat(k,j)+dh(k)*(b.m-ratio(11+j,20));};
        slope=dh(3);
        mu=lambda+get(0)+v(3);
        if(lo>=830){mu=mu+5*get(1)*(b.m-ratio(83,100));slope=slope+5*get(1);}
        if(lo>=1000){mu=mu+5*get(2)*(b.m-1);slope=slope+5*get(2);}
        delta=slope*b.h;
        range=mu+D(-delta.mag(),delta.mag());
        D y[T+1]; pair_poly(harmonic,b,y);
        for(auto& x:y)x=x*.5;
        D z=b.m-.75;
        y[0]=y[0]+sign*(v(17)+z*(get(15)+z*get(16)));
        y[1]=y[1]+sign*b.h*(dh(17)+get(15)+2*get(16)*z);
        y[2]=y[2]+sign*sq(b.h)*get(16);
        q.set(y);
    }
};

inline double nonedge(const Harmonics &h,int lo,int hi,double eps,int& arg,uint64_t *visits=nullptr){
    double best=-1e100,bound=best;
    for(int u;lo<hi;lo=u){
        u=min(hi,lo+50);
        D y[T+1]; pair_poly(h,polynomial_basis(lo,u),y);
        Poly q; q.set(y);
        auto visit=[&](auto &visit,int a,int b,double l,double r,double K)->void{
            if(visits)++*visits;
            double t=arc(l,r,K);
            if(max(l,r)>best){best=max(l,r);arg=lo*Unit+(l>=r?a:b)*(u-lo);}
            if(b-a==1 || t<=best+eps){bound=max(bound,t);return;}
            int m=(a+b)/2; double v=q.at(m);
            visit(visit,a,m,l,v,mul(.25,K));
            visit(visit,m,b,v,r,mul(.25,K));
        };
        visit(visit,0,Unit,q.at(0),q.at(Unit),max(0.,q.K));
    }
    return bound;
}
}
