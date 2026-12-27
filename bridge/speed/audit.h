#pragma once
// Independent upper bound on the best score attainable for the given
// multipliers. Each face and each nonedge uses its own admissible sample.
#include "polynomial.h"
namespace speed {
struct Audit {
    cert::Poly p[300];
    Z top;
    I chord(int arg,cert::Range box) {
        check(box.lo*Unit<=arg && arg<=box.hi*Unit);
        cert::Wide t=cert::Wide(arg)*cert::U;
        return I(cert::div_lo(t,Unit*1000),-cert::div_lo(-t,Unit*1000));
    }
    I pair(int e,I r){
        I x=1-sq(r)/2,b=x,a=1,y=-r.inv();
        for(int i=1;i<=13;i++){
            y=y+p[e].h[i-1]*b;
            I t=((2*i+1)*x*b-i*a)/(i+1);
            a=b;b=t;
        }
        return y;
    }
    void check_bound(Z u,I sample) {
        check(sample.a<=u);
        top=cert::guard(cert::Wide(top)-sample.a);
    }
    I face_sample(const Face& f,const int *arg,const cert::Range *box,const curve::InputData<24>& w,I *r,I *s) {
        I a[3],v;
        for(int j=0;j<3;j++){
            r[j]=chord(arg[j],box[f.e[j]]);
            a[j]=sq(r[j]);
        }
        I d=4*a[0]*a[1]-sq(a[0]+a[1]-a[2])-a[0]*a[1]*a[2]/sq(cert::rat(face_limit,1000));
        check(d.a>=0);
        for(int i=0;i<3;i++){
            int j=(i+1)%3,k=(i+2)%3,e=f.e[i];
            I angle=cert::asin_center((a[j]+a[k]-a[i])/(r[j]*r[k]*(4-a[i]).sqrt()));
            s[i]=angle;
            auto rate=[&](int n){return curve::read(w.edge[e][n]);};
            I z=r[i]-cert::rat(3,4);
            I q=z*(rate(15)+z*rate(16));
            I mu=curve::read(w.lambda[f.i[j]])+curve::read(w.lambda[f.i[k]])+rate(0)+
                 5*(rate(1)*pos(r[i]-cert::rat(83,100))+rate(2)*pos(r[i]-1));
            for(int n=0;n<12;n++){
                I z=20*r[i]-12-n,t=pos(1-pos(z)-pos(-z));
                mu=mu+t*rate(3+n);
                q=q+t*rate(17+n);
            }
            v=v+pair(e,r[i])/2+f.sign[i]*q+mu*angle;
        }
        return v;
    }
    void face(Z u,const Face& f,const int *arg,const cert::Range *box,const curve::InputData<24>& w) {
        I r[3],s[3];
        check_bound(u,face_sample(f,arg,box,w,r,s));
    }
};
}
