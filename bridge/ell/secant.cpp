#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <algorithm>
#include <array>
#include <cassert>
#include <ctime>
using namespace std;
struct I {
    double l,h;
    I():l(0),h(0){}
    I(double a):l(a),h(a){}
    I(double a,double b):l(a),h(b){}
    double mag()const{return max(abs(l),abs(h));}
    double wid()const{return h-l;}
    double mid()const{return (l+h)*.5;}
};
constexpr double E=0x1p-43;
inline I widen(double x,double y){
    return I(x-E*(abs(x)+1),y+E*(abs(y)+1));
}
inline I operator+(I x,I y){return widen(x.l+y.l,x.h+y.h);}
inline I operator-(I x,I y){return widen(x.l-y.h,x.h-y.l);}
inline I operator-(I x){return {-x.h,-x.l};}
inline I operator*(I x,I y){
    double a=x.l*y.l,b=x.l*y.h,c=x.h*y.l,d=x.h*y.h;
    return widen(min(min(a,b),min(c,d)),max(max(a,b),max(c,d)));
}
inline I inv(I x){assert(x.l>0);return widen(1/x.h,1/x.l);}
inline I operator/(I x,I y){return x*inv(y);}
inline I sq(I x){
    double a=x.l*x.l,b=x.h*x.h;
    return widen(x.l<=0&&x.h>=0?0:min(a,b),max(a,b));
}
inline I root(I x){assert(x.h>=0);return widen(sqrt(max(0.,x.l)),sqrt(x.h));}
inline I pos(I x){return {max(0.,x.l),max(0.,x.h)};}
inline bool cap(I& x,I y){x.l=max(x.l,y.l);x.h=min(x.h,y.h);return x.l<=x.h;}
using Box=array<I,5>;
struct Geo{I a,s,c,t,k;};
const I L=widen(4.35,4.35);
double force=1.925;
struct Src {
    I r,t,x,y,z,u,v,A,B,D,h;
    bool build(Geo g,I i,I j,bool inner){
        r=i;t=j;
        I a=g.a,s=g.s,c=g.c;
        I R=sq(r),T=sq(t);
        x=(T-R)/(2*a);
        z=(4-R-T)/(4*c);
        I Y=1-sq(x)-sq(z);
        if(Y.h<0)return false;
        y=root(Y);
        if(inner){
            I ymin=widen(.812,.812)*r*t/(widen(1.168,1.168)*c);
            if(!cap(y,{ymin.l,1}))return false;
        }
        u=inv(r*R);v=inv(t*T);
        I ka=c*x-s*z,kb=c*x+s*z;
        cap(ka,(T-sq(a)-g.t*R)/(2*a*c));
        cap(kb,(sq(a)+g.t*T-R)/(2*a*c));
        I F=ka*u-kb*v;
        A=F;B=y*(u-v);
        if(inner){
            I pr=pos(1-inv(L*sq(R))),pt=pos(1-inv(L*sq(T)));
            D=L*(1-root((sq(pr)+sq(pt))/2));
            if(D.l<0)D.l=0;
        }else D=root((sq(sq(R))+sq(sq(T)))/2)/(sq(R)*sq(T));
        if(!inner)cap(D,root((inv(sq(sq(R)))+inv(sq(sq(T))))/2));
        return true;
    }
};
inline I diff(I r,I u){return 2*(sq(r)+r*u+sq(u))/(r+u)/(r*r*r*u*u*u);}
struct Vec {
    I x,y,z;
};
I dot(Vec u,Vec v){return u.x*v.x+u.y*v.y+u.z*v.z;}
I norm2(Vec u){return sq(u.x)+sq(u.y)+sq(u.z);}
bool test(Geo g,Src p,Src q,bool inner,bool other=false){
    if(other){q.y=-q.y;q.B=-q.B;}
    I rhs=g.a*sq(g.k)*p.D*q.D;
    if(!inner)rhs=rhs*sq(widen(force,force));
    I l2=sq(p.x-q.x)+sq(p.y-q.y)+sq(p.z-q.z);
    I df=sq(p.A-q.A)+sq(p.B-q.B);
    if(inner?df.l>(rhs*l2).h:df.h<(rhs*l2).l)return true;
    I s=g.s,c=g.c,X=(p.x+q.x)/2,Y=(p.y+q.y)/2,Z=(p.z+q.z)/2;
    I U=(p.u+q.u)/2,V=(p.v+q.v)/2;
    I du=diff(p.r,q.r),dv=diff(p.t,q.t);
    I aa=(c*X-s*Z)*du,bb=(c*X+s*Z)*dv;
    Vec a{c*(U-V)+s*(aa+bb),0.,-s*(U+V)+c*(aa-bb)};
    Vec b{s*Y*(du+dv),U-V,c*Y*(du-dv)};
    Vec m{X,Y,Z};
    I aa2=norm2(a),bb2=norm2(b),ab=dot(a,b);
    auto check=[&](I A,I B,I C){
        I x=inner?A-rhs:rhs-A,y=inner?B-rhs:rhs-B;
        return x.l>0&&y.l>0&&(x*y).l>sq(C).h;
    };
    if(!inner&&check(aa2,bb2,ab))return true;
    I m2=norm2(m);
    if(m2.l<=0)return false;
    I am=dot(a,m),bm=dot(b,m);
    I D=inv(m2);
    if(check(aa2-sq(am)*D,bb2-sq(bm)*D,ab-am*bm*D))return true;
    Vec M{-a.z*Y,a.z*X-a.x*Z,a.x*Y};
    Vec N{b.y*Z-b.z*Y,b.z*X-b.x*Z,b.x*Y-b.y*X};
    I ka=c*X-s*Z,kb=c*X+s*Z;
    cap(M.y,-s*(U+V)*X-c*(U-V)*Z+sq(ka)*du-sq(kb)*dv);
    cap(N.y,Y*(du*ka-dv*kb));
    cap(N.x,(U-V)*Z-c*sq(Y)*(du-dv));
    cap(N.z,s*sq(Y)*(du+dv)-(U-V)*X);
    if(check(norm2(M)*D,norm2(N)*D,dot(M,N)*D))return true;
    I A=norm2(M),B=norm2(N),C=dot(M,N);
    cap(A,aa2*m2-sq(am));cap(B,bb2*m2-sq(bm));cap(C,ab*m2-am*bm);
    return check(A*D,B*D,C*D);
}
long long visits=0;
double tim=0;
int maxdepth=0;
long long limit=500000000;
unsigned long long splitting[6]={};
bool visit(Box box,bool inner,I k,int depth){
    visits++;maxdepth=max(maxdepth,depth);
    if(visits%10000000==0)fprintf(stderr,"visited %lld in %.2fs\n",visits,clock()*1./CLOCKS_PER_SEC);
    if(visits>limit)return false;
    for(int j=2;j<=4;j++){box[1].h=min(box[1].h,box[j].h);box[j].l=max(box[1].l,box[j].l);}
    if(box[1].l>box[1].h)return true;
    I a=box[0],s=a/2,c=root(1-sq(s));
    Geo g{a,s,c,1-sq(a)/2,k};
    Src p,q;
    if(!p.build(g,box[1],box[2],inner)||!q.build(g,box[3],box[4],inner))return true;
    if(test(g,p,q,inner)&&(inner||test(g,p,q,inner,true)))return true;
    int j=0;double best=0;
    for(int i=0;i<5;i++){
        double score=box[i].wid()*(i?1./box[i].mid():.8);
        if(score>best)best=score,j=i;
    }
    if(depth>=90){
        for(I x:box)fprintf(stderr,"[%.9f,%.9f] ",x.l,x.h);
        fprintf(stderr,"failed\n");return false;
    }
    splitting[j]++;
    I t=box[j];double m=t.mid();
    box[j].h=m;
    if(!visit(box,inner,k,depth+1))return false;
    box[j].l=m;box[j].h=t.h;
    return visit(box,inner,k,depth+1);
}
int main(int argc,char**argv){
    bool inner=atoi(argv[1]);double a=atof(argv[2]),b=atof(argv[3]),k=atof(argv[4]);force=atof(argv[5]);if(argc>6)limit=atoll(argv[6]);
    I d=inner?widen(.5838,1.168):widen(.925,2);d.h=min(2.,d.h);
    bool ok=visit(Box{widen(a,b),d,d,d,d},inner,widen(k,k),0);
    printf("%d %.4f %.4f %.5f %.5f %s maxdepth %d visits %lld time %.3f\n",inner,a,b,k,force,ok?"proved":"unfinished",maxdepth,visits,clock()*1./CLOCKS_PER_SEC);
    return ok ? 0 : 1;
}
