#pragma once
#include <source_location>
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <utility>
#include <vector>
#include <unordered_map>
#include <limits>
#include "graph.h"
namespace cert {
using Z=int64_t;
using Wide=__int128;
constexpr int B=42;
constexpr Z U=Z(1)<<B, cap=Z(1)<<60;
inline void check(bool b,std::source_location loc=std::source_location::current()) {if(!b) {std::fprintf(stderr,"cell proof rejected at %s line %u\n",loc.file_name(),loc.line());std::abort();}}
inline Z guard(Wide x){check(-cap<=x&&x<=cap);return Z(x);}
inline Z down(Wide x){return guard(x>>B);}
inline Z up(Wide x){return -down(-x);}
inline Z div_lo(Wide x,Z d){check(d>0);return guard((x<0?x-(d-1):x)/d);}
inline Z rootlo(Z x){
    check(x>=0);
    Wide p=Wide(U)*x;
    Z a=std::sqrt((double)p);
    check(a>=0&&a<cap);
    while(Wide(a)*a>p)--a;
    while(Wide(a+1)*(a+1)<=p)++a;
    return a;
}
struct I{
    Z a,b;
    I():a(0),b(0){}
    I(int n):a(guard(Wide(n)*U)),b(a){}
    I(Z l,Z h):a(l),b(h){check(-cap<=l&&l<=h&&h<=cap);}
    Z mag()const{return std::max(-a,b);}
    I inv()const{check(a>0);return I(div_lo(Wide(U)*U,b),-div_lo(-Wide(U)*U,a));}
    I sqrt()const{return I(rootlo(a),1+rootlo(b));}
    friend I operator+(I x,I y){return I(x.a+y.a,x.b+y.b);}
    friend I operator-(I x,I y){return I(x.a-y.b,x.b-y.a);}
    friend I operator-(I x){return I(-x.b,-x.a);}
    friend I operator*(I x,I y){
        Wide a=Wide(x.a)*y.a,b=Wide(x.a)*y.b,c=Wide(x.b)*y.a,d=Wide(x.b)*y.b;
        return I(down(std::min(std::min(a,b),std::min(c,d))),up(std::max(std::max(a,b),std::max(c,d))));
    }
    friend I operator*(int i,I x){
        if(i<0)return -(int(-i)*x);
        return I(guard(Wide(i)*x.a),guard(Wide(i)*x.b));
    }
    friend I operator/(I x,int d){return I(div_lo(x.a,d),-div_lo(-x.b,d));}
    friend I operator/(I x,I y){return x*y.inv();}
    friend I pos(I x){return I(std::max(Z(0),x.a),std::max(Z(0),x.b));}
    friend I sq(I x){return I(x.a<=0&&x.b>=0?0:down(std::min(Wide(x.a)*x.a,Wide(x.b)*x.b)),up(Wide(x.mag())*x.mag()));}
};
inline I point(Z a){return I(a,a);}
inline I rat(int p,int q){return I(p)/q;}
inline I derivative_pos(I x){return I(x.a>0?U:0,x.b<0?0:U);}
inline I asin_center(I x){
    I t=x/(1+(1-sq(x)).sqrt());
    t=t/(1+(1+sq(t)).sqrt());
    check(12*t.mag()<=5*U);
    I t2=sq(t),v;
    for(int k=16;k>=0;k--)v=rat(1,2*k+1)-v*t2;
    return 4*(t*v+I(-1,1));
}
inline I twopi(){
    // 2*pi = 12*asin(1/2)
    return 12*asin_center(rat(1,2));
}
constexpr int LMAX=13, RANKMAX=16, FQ=22;
struct Witness{
    int32_t y[LMAX][25][RANKMAX],lam[25],edge[69][5];
};
inline I fixed(int32_t v){
    check(std::abs(Z(v))<=2*(Z(1)<<FQ));
    return point(Z(v)*(Z(1)<<(B-FQ)));
}
struct Segment {
    I m,h,d;
    Segment(I a,I b):m((a+b)/2),h((b-a)/2),d(a.a,b.b){check(a.a>0&&a.b<b.a);}
};
struct Basis{
    I p[LMAX+1][2*LMAX+1];
    void make(const Segment &s){
        p[0][0]=I(1);
        p[1][0]=1-sq(s.m)/2;p[1][1]=-s.m*s.h;p[1][2]=-sq(s.h)/2;
        for(int i=1;i<LMAX;i++)for(int j=0;j<=2*i+2;j++){
            I x;
            for(int k=std::max(0,j-2*i);k<=std::min(2,j);k++)x=x+p[1][k]*p[i][j-k];
            p[i+1][j]=((2*i+1)*x-i*p[i-1][j])/(i+1);
        }
    }
};
struct Poly{
    I h[LMAX];
    // Center value and derivative on [-1,1] in the local parameter.
    std::pair<I,I> eval(const Basis &p,const Segment &s)const{
        I y[2*LMAX+1];
        for(int l=1;l<=LMAX;l++)for(int j=0;j<=2*l;j++)y[j]=y[j]+h[l-1]*p.p[l][j];
        Z r=0;
        for(int j=2;j<=2*LMAX;j++)r=guard(r+Wide(j)*y[j].mag());
        return {y[0]-s.m.inv(),y[1]+I(-r,r)+s.h*sq(s.d.inv())};
    }
};
struct Range{
    int lo=580,hi=1175; // closed thousandths of chord
};
struct Dyad {
    Range span;
    std::unordered_map<unsigned,std::pair<Segment,Basis>> data;
    explicit Dyad(Range r):span(r){}
    const std::pair<Segment,Basis>& get(unsigned code){
        check(code>0&&code<(1u<<18));
        auto found=data.find(code);
        if(found!=data.end())return found->second;
        unsigned d=1u<<(31-__builtin_clz(code)),i=code-d;
        auto edge=[&](unsigned j){return (rat(span.lo,1000)+rat(span.hi-span.lo,1000)*rat(j,d));};
        auto p=data.emplace(code,std::make_pair(Segment(edge(i),edge(i+1)),Basis{})).first;
        p->second.second.make(p->second.first);
        return p->second;
    }
};
}
