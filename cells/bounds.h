#pragma once
#include "enclose.h"
#include <map>
#include <optional>
#include <functional>
#include <tuple>
namespace cert {
struct Side {
    I m,h,d,q,dq,mu,imu,dmu;
    Side(const Segment &seg,const std::pair<I,I>& z,const std::array<I,5>& r):m(seg.m),h(seg.h),d(seg.d) {
        I t=rat(3,4),l=rat(83,100);
        q=z.first/2+(m-t)*(r[3]+r[4]*(m-t));
        dq=z.second/2+h*(r[3]+2*r[4]*(d-t));
        mu=r[0]+5*(r[1]*pos(m-l)+r[2]*pos(m-1));
        imu=r[0]+5*(r[1]*pos(d-l)+r[2]*pos(d-1));
        dmu=5*(r[1]*derivative_pos(d-l)+r[2]*derivative_pos(d-1));
    }
};
struct Geometry {
    bool discarded=false, split=false,seed=false;
    I angle[3],g[3][3],ga[3][3];
    Geometry(const std::array<const Side*,3>& x){
        I a[3],c[3],A[3],d[3];
        for(int i=0;i<3;i++){a[i]=x[i]->d;c[i]=x[i]->m;A[i]=sq(a[i]);d[i]=sq(c[i]);}
        auto det=[&](I f){
            I val=4*d[0]*d[1]-sq(d[0]+d[1]-d[2])-f*d[0]*d[1]*d[2];
            for(int i=0;i<3;i++){
                I p=A[(i+1)%3],q=A[(i+2)%3];
                val=val+(A[i]-d[i])*(2*(p+q-A[i])-f*p*q);
            }
            return val;
        };
        seed=(4*d[0]*d[1]-sq(d[0]+d[1]-d[2])-sq(rat(607,1000)).inv()*d[0]*d[1]*d[2]).a>0;
        if(det(sq(rat(607,1000)).inv()).b<0){discarded=true;return;}
        I disc=det(I(1));if(disc.a<=0||disc.a<U/4096){split=true;return;}
        I D=disc.sqrt().inv();
        for(int i=0;i<3;i++){
            int j=(i+1)%3,k=(i+2)%3;
            I t=(d[j]+d[k]-d[i])/(c[j]*c[k]*(4-d[i]).sqrt());
            if(t.mag()>=U){split=true;return;}
            angle[i]=asin_center(t);
            g[i][0]=D*a[i]*(A[j]+A[k]-A[i])/(4-A[i]);
            g[i][1]=D*(A[i]+A[j]-A[k])/a[i];
            g[i][2]=D*(A[i]+A[k]-A[j])/a[i];
        }
        for(int i=0;i<3;i++) {
            ga[i][i]=angle[i];
            for(int j=0;j<3;j++){
                I deriv=i==j?g[j][0]-g[j][1]-g[j][2]:g[j][(i-j+3)%3];
                I h=x[j]->h; Z w=(deriv*h).mag();
                ga[i][i]=ga[i][i]+I(-w,w);
            }
        }
    }
};
using Price=std::array<I,5>;
struct Proof {
    std::map<std::pair<int,int>,Dyad> dyads;
    std::unordered_map<uint64_t,Geometry> cache;
    uint64_t visits=0,univ=0;
    Dyad& pool(Range a){
        auto key=std::make_pair(a.lo,a.hi);
        return dyads.try_emplace(key,a).first->second;
    }
    Z nonedge(Dyad &t,const Poly& p,Z eps){
        Z best=-1000*U;
        std::function<void(unsigned)> visit=[&](unsigned code){
            auto& [s,b]=t.get(code);univ++;
            auto [v,d]=p.eval(b,s);
            best=std::max(best,v.b);
            if(v.b+d.mag()<=best+eps)return;
            if(code>=(1u<<17)){best=std::max(best,guard(v.b+d.mag()));return;}
            visit(2*code);visit(2*code+1);
        };
        visit(1);return best+eps;
    }
    Z face(Dyad* t[3],const Poly* p[3],Price m[3],Z eps,bool common){
        std::unordered_map<unsigned,Side> rows[3];
        Z best=-1000*U;
        std::function<void(std::array<unsigned,3>)> visit=[&](std::array<unsigned,3> code){
            visits++;
            std::array<const Side*,3> x;
            for(int i=0;i<3;i++){
                auto it=rows[i].find(code[i]);
                if(it==rows[i].end()){
                    auto& [s,b]=t[i]->get(code[i]);
                    it=rows[i].try_emplace(code[i],s,p[i]->eval(b,s),m[i]).first;
                }
                x[i]=&it->second;
            }
            uint64_t key=code[0]+(uint64_t(code[1])<<18)+(uint64_t(code[2])<<36);
            if(cache.size()>400000)cache.clear();
            std::optional<Geometry> own;
            const Geometry &z=common ? cache.try_emplace(key,x).first->second : own.emplace(x);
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
                if(z.seed||extra<=eps) best=std::max(best,v.b);
                if(v.b+extra<=best+eps)return;
                if(*std::max_element(code.begin(),code.end())>=(1u<<17)){best=std::max(best,v.b+extra);return;}
            }else for(int i=0;i<3;i++)w[i]=x[i]->h.mag();
            for(int i=1;i<3;i++)if(w[i]>w[ix])ix=i;

            code[ix]*=2;visit(code);code[ix]++;visit(code);
        };

        // Evaluate a few seed cells first to raise the running upper estimate.
        // Include a good initial sample, but never trust it for rejection.
        for(int i=4;i<=7;i++)for(int j=4;j<=7;j++)for(int k=4;k<=7;k++){
            std::array<unsigned,3> u={unsigned(i),unsigned(j),unsigned(k)};
            std::array<const Side*,3>x;
            for(int r=0;r<3;r++) {
                auto& [s,b]=t[r]->get(u[r]);
                x[r]=&rows[r].try_emplace(u[r],s,p[r]->eval(b,s),m[r]).first->second;
            }
            Geometry z(x);
            if(!z.split&&!z.discarded&&z.seed){
                I v;for(int r=0;r<3;r++)v=v+x[r]->q+x[r]->mu*z.angle[r];
                best=std::max(best,v.b);
            }
        }
        visit({1,1,1});

        return best+eps;
    }
    I bound(const Graph &g,const Witness &w,const Range B[300],Z eps,Z et,const I* target=nullptr,I beta=I()){
        I total;Poly p[300];I C[25];
        for(int j=0;j<25;j++){
            C[j]=fixed(w.lam[j]);total=total+twopi()*C[j];
            for(int l=0;l<LMAX;l++)for(int r=0;r<RANKMAX;r++)total=total-sq(fixed(w.y[l][j][r]))/2;
        }
        for(int e=0;e<300;e++){
            auto [i,j,d]=e<69?g.edge[e]:g.other[e-69];
            for(int l=0;l<LMAX;l++){
                Wide t=0;for(int r=0;r<RANKMAX;r++)t+=Wide(w.y[l][i][r])*w.y[l][j][r];
                p[e].h[l]=I(div_lo(t,4),-div_lo(-t,4));
            }
            if(target && e<69){
                // Certify E - beta * sum_e (t_e - target_e)^2 using P1,P2.
                p[e].h[0]=p[e].h[0]-2*beta*target[e];
                p[e].h[1]=p[e].h[1]+beta*rat(2,3);
                total=total-beta*(rat(1,3)+sq(target[e]));
            }
            if(e>=69)total=total-point(nonedge(pool(B[e]),p[e],et));
        }
        for(auto &f:g.face){
            Price m[3];const Poly *polys[3];Dyad *t[3];bool common=true;
            for(int i=0;i<3;i++){
                int e=f.e[i];polys[i]=p+e;t[i]=&pool(B[e]);
                common&=B[e].lo==580&&B[e].hi==1175;
                for(int j=0;j<5;j++)m[i][j]=(j<3?1:f.sign[i])*fixed(w.edge[e][j]);
                check(m[i][0].a>=0&&m[i][1].a>=0&&m[i][2].a>=0);
                m[i][0]=m[i][0]+C[f.i[(i+1)%3]]+C[f.i[(i+2)%3]];
            }
            total=total-point(face(t,polys,m,eps,common));
        }
        return total;
    }
};
}
