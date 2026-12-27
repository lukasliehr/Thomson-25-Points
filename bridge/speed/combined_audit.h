#pragma once
#include "audit.h"
namespace speed {
struct CombinedAudit : Audit {
    static I grid42(double x){
        Z n=static_cast<Z>(x*0x1p42);
        check(n*0x1p-42==x);
        return cert::point(n);
    }
    static I magnitude(I x){return pos(x)+pos(-x);}
    static I threshold(const Diagonal& h,int j){
        return grid42(h.chord)+cert::rat(j==0?0:j==1?9:-9,100);
    }
    void other(Z u,int e,I r,const Extra& ex) {
        I value=pair(e,r);
        for(int p:ex.opposite[e]){
            const auto &h=ex.diag[p];
            value=value+r*(grid42(h.p[1])-grid42(h.p[0]));
            for(int j=0;j<3;j++){
                I t=threshold(h,j);
                value=value-grid42(h.p[2+2*j])*sq(pos(r-t))-grid42(h.p[3+2*j])*sq(pos(t-r));
            }
        }
        check_bound(u,value);
    }
    void face(Z u,const Face& f,const int *arg,const cert::Range *box,const curve::InputData<24>& w,const Extra& ex) {
        I r[3],s[3];
        I value=face_sample(f,arg,box,w,r,s);
        for(int i=0;i<3;i++){
            const auto& d=ex.diag[f.e[i]];
            int sign=-f.sign[i];
            I a=r[i],q=1-sq(r[(i+1)%3])/2,t=1-sq(r[(i+2)%3])/2;
            I z=a-grid42(d.center);
            I x=(q+t)/(4-sq(a)).sqrt(),y=sign*(t-q)/a,n=sign*(1-sq(x)-sq(y)).sqrt();
            I A=sign*(grid42(d.c[0])*x+grid42(d.c[1])*y+grid42(d.c[2])*n);
            I offset=sign*(grid42(d.shift[0])+grid42(d.shift[1])*z);
            I B=(sq(x-grid42(d.r[0][0])-grid42(d.r[1][0])*z)+
                 sq(y-grid42(d.r[0][1])-grid42(d.r[1][1])*z)+
                 sq(n-grid42(d.r[0][2])-grid42(d.r[1][2])*z)).sqrt();
            value=value+grid42(d.p[0])*B-grid42(d.p[1])*A;
            for(int j=0;j<3;j++){
                I m=threshold(d,j)/2;
                value=value+2*(grid42(d.p[2+2*j])*sq(pos(B-m))+grid42(d.p[3+2*j])*sq(pos(m+offset-A)));
            }
        }
        for(const auto& row:ex.lines[ex.index]){
            I z=grid42(row.offset);
            for(int i=0;i<3;i++)
                z=z+grid42(row.s[i])*s[i]+grid42(row.b[i])*r[i]+grid42(row.d[i])*magnitude(r[i]-grid42(ex.knots[f.e[i]]));
            value=value+(row.negative?-1:1)*magnitude(z);
        }
        check_bound(u,value);
    }
};
}
