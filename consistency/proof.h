#pragma once
#include "../cells/bounds.h"
#include <memory>
#include <fstream>
#include <iostream>
namespace curve {
using namespace cert;
constexpr int knots=12;
constexpr int count=5+2*knots;
constexpr int scale=26;
template<int Width> struct InputData{
    static_assert(Width>=1&&Width<=25);
    int32_t y[13][25][Width],lambda[25],edge[69][count];
};
using Input=InputData<16>;
inline I read(int32_t v){
    check(std::abs(Z(v)) <= 2*(Z(1)<<scale));
    return point(Z(v)*(Z(1)<<(B-scale)));
}
inline void include(I &x,I y){
    x.a=std::min(x.a,y.a);x.b=std::max(x.b,y.b);
}
struct Rates{
    Price base;
    I shift[knots+2],pressure[knots+2],ds[knots+1],dp[knots+1];
    void setup(const int32_t* row,I s,int dir,bool coplanar=false){
        for(int j=0;j<3;j++){base[j]=read(row[j]);check(coplanar||base[j].a>=0);}
        base[0]=base[0]+s;
        for(int j=3;j<5;j++)base[j]=dir*read(row[knots+j]);
        for(int j=0;j<knots;j++){
            pressure[j+1]=read(row[3+j]);check(coplanar||pressure[j+1].a>=0);
            shift[j+1]=dir*read(row[5+knots+j]);
        }
        for(int j=0;j<=knots;j++){
            ds[j]=20*(shift[j+1]-shift[j]);
            dp[j]=20*(pressure[j+1]-pressure[j]);
        }
    }
    void adjust(Side& x)const{
        I dshift,dpress,cs,cp;
        // The chord range is inside [.55,1.20]. Coordinates in units .05.
        I r=20*x.d-11, m=20*x.m-11;
        check(r.a>=0&&r.b<(knots+1)*cert::U);
        int a=int(r.a>>B), b=int(r.b>>B), mid=int(m.a>>B);
        dshift=ds[a];dpress=dp[a];
        for(int k=a+1;k<=b;k++){include(dshift,ds[k]);include(dpress,dp[k]);}
        cs=shift[mid]+(m-mid)*(shift[mid+1]-shift[mid]);
        cp=pressure[mid]+(m-mid)*(pressure[mid+1]-pressure[mid]);
        if(int(m.b>>B)!=mid){
            int k=int(m.b>>B);
            check(k==mid+1);
            include(cs,shift[k]+(m-k)*(shift[k+1]-shift[k]));
            include(cp,pressure[k]+(m-k)*(pressure[k+1]-pressure[k]));
        }
        x.q=x.q+cs;
        x.dq=x.dq+x.h*dshift;
        x.mu=x.mu+cp;
        Z width=(x.h*dpress).mag();
        x.imu=x.imu+cp+I(-width,width);
        x.dmu=x.dmu+dpress;
    }
};
struct Cells{
    unsigned generation=0;
    Dyad *t{};
    const Poly *p{};
    const Rates *m{};
    std::vector<std::pair<unsigned,std::optional<Side>>> values;
    void start(Dyad& t1,const Poly& p1,const Rates& m1){
        check(++generation!=0);
        t=&t1;p=&p1;m=&m1;
    }
    const Side* get(unsigned k){
        if(values.size()<=k)values.resize(std::max(size_t(512),2*size_t(k)));
        auto& [g,v]=values[k];
        if(g==generation)return &*v;
        auto& [s,b]=t->get(k);
        v.emplace(s,p->eval(b,s),m->base);m->adjust(*v);g=generation;
        return &*v;
    }
};
struct Verifier {
    Proof orig;
    // A direct-mapped cache for the common chord domains. Collisions only replace entries.
    struct Cell{uint64_t key=0;std::optional<Geometry> z;};
    static constexpr int lg=19;
    std::unique_ptr<Cell[]> cache=std::make_unique<Cell[]>(1<<lg);
    Cells rows[3];
    Z face(Dyad* t[3],const Poly* p[3],const Rates m[3],Z eps,bool common){
        for(int j=0;j<3;j++)rows[j].start(*t[j],*p[j],m[j]);
        Z best=-1000*cert::U;
        auto visit=[&](auto &visit,std::array<unsigned,3> code)->void{
            orig.visits++;
            std::array<const Side*,3>x;
            for(int j=0;j<3;j++){
                check(code[j]>0&&code[j]<(1u<<18));
                x[j]=rows[j].get(code[j]);
            }
            uint64_t key=code[0]+(uint64_t(code[1])<<18)+(uint64_t(code[2])<<36);
            auto &u=cache[(key*0x9e3779b97f4a7c15ull)>>(64-lg)];
            if(common&&u.key!=key){u.z.emplace(x);u.key=key;}
            std::optional<Geometry> own;
            const Geometry &z=common?*u.z:own.emplace(x);
            if(z.discarded)return;
            Z w[3];int ix=0;
            if(!z.split){
                I v; Z extra=0;
                for(int i=0;i<3;i++){
                    int j=(i+1)%3,k=(i+2)%3;
                    v=v+x[i]->q+x[i]->mu*z.angle[i];
                    I y=x[i]->imu*z.g[i][0]+(x[j]->imu-x[i]->imu)*z.g[i][1]+(x[k]->imu-x[i]->imu)*z.g[i][2];
                    I g=x[i]->dq+x[i]->h*(x[i]->dmu*z.ga[i][i]+y);
                    w[i]=g.mag();extra=guard(extra+w[i]);
                }
                if(z.seed||extra<=eps)best=std::max(best,v.b);
                if(v.b+extra<=best+eps)return;
                if(*std::max_element(code.begin(),code.end())>=(1u<<17)){best=std::max(best,v.b+extra);return;}
            }else for(int i=0;i<3;i++)w[i]=x[i]->h.mag();
            for(int i=1;i<3;i++)if(w[i]>w[ix])ix=i;
            code[ix]*=2;visit(visit,code);++code[ix];visit(visit,code);
        };
        // Any initial value works. Locate large values without assuming a maximizer.
        for(int i=8;i<16;i++)for(int j=8;j<16;j++)for(int k=8;k<16;k++){
            std::array<const Side*,3>x{rows[0].get(i),rows[1].get(j),rows[2].get(k)};
            Geometry z(x);
            if(z.seed&&!z.split&&!z.discarded){
                I v;for(int a=0;a<3;a++)v=v+x[a]->q+x[a]->mu*z.angle[a];
                best=std::max(best,v.b);
            }
        }
        visit(visit,{1,1,1});
        return guard(best+eps);
    }
    template<int Width> Z bound(const Graph &g,const InputData<Width> &w,const Range B[300],Z eps,const bool *coplanar=nullptr){
        I total;Poly p[300];I C[25];
        for(int j=0;j<25;j++){
            C[j]=read(w.lambda[j]);total=total+twopi()*C[j];
            for(int l=0;l<13;l++)for(int r=0;r<Width;r++)total=total-sq(read(w.y[l][j][r]))/2;
        }
        for(int e=0;e<300;e++){
            auto [i,j,d]=e<69?g.edge[e]:g.other[e-69];
            for(int l=0;l<13;l++){
                Wide t=0;for(int r=0;r<Width;r++)t+=Wide(w.y[l][i][r])*w.y[l][j][r];
                constexpr int denom=1<<(2*scale-cert::B);
                p[e].h[l]=I(div_lo(t,denom),-div_lo(-t,denom));
            }
            if(e>=69)total=total-point(orig.nonedge(orig.pool(B[e]),p[e],eps/150));
        }
        for(auto &f:g.face){
            Rates m[3];const Poly *polys[3];Dyad *t[3];bool common=true;
            for(int i=0;i<3;i++){
                int e=f.e[i];polys[i]=p+e;t[i]=&orig.pool(B[e]);
                common&=B[e].lo==580&&B[e].hi==1175;
                m[i].setup(w.edge[e],C[f.i[(i+1)%3]]+C[f.i[(i+2)%3]],f.sign[i],coplanar&&coplanar[e]);
            }
            total=total-point(face(t,polys,m,eps,common));
        }
        return total.a;
    }
};
}
