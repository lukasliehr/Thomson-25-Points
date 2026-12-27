// Cover polar annuli by dyadic rectangles and sharpen the allowed distances.
#include "../cells/enclose.h"
#include <iostream>
#include <array>
namespace cert {
using V=std::array<I,3>;
static V P[25],A[25],Bv[25];
static bool omitted[25];
static I delta;
static Z D[25];
static const Z limit=629*(U/1024); // .6142578125
static const I sep=rat(5838,10000);
static long long visits=0;
static I dot(const V& x,const V& y){
    I t;
    for(int k=0;k<3;k++) t=t+x[k]*y[k];
    return t;
}
struct Tile {
    Z lo,hi,l,h;
    int sign;
};
static Z inspect(const int i,Tile z,bool match,Z base,int depth){
    if((!match && z.hi<=base) || z.lo>D[i])return base;
    check(depth<52 && ++visits<30000000LL);
    I t=point(z.l+z.h)/2,d=point(z.lo+z.hi)/2;
    I e=point(std::max<Z>(0,std::max(z.l,-z.h)));
    I ad=rat(1056,1000)*point(z.hi-z.lo)/2;
    I at=point(z.hi)*point(z.h-z.l)/(1+sq(e));
    I rho=(sq(ad)+sq(at)).sqrt();
    auto split=[&](){
        Tile a=z,b=z;
        if(ad.b>=at.b){
            Z m=(z.lo+z.hi)/2;
            check(z.lo<m && m<z.hi); a.lo=b.hi=m;
        }else{
            Z m=(z.l+z.h)/2;
            check(z.l<m && m<z.h); a.l=b.h=m;
        }
        Z u=inspect(i,a,match,base,depth+1);
        return inspect(i,b,match,u,depth+1);
    };
    if(rho.b>U/5)return split();
    I c=1-sq(d)/2,s=d*(1-sq(d)/4).sqrt();
    I x=z.sign*(1-sq(t))/(1+sq(t)),y=2*t/(1+sq(t));
    V Y{};
    for(int k=0;k<3;k++)Y[k]=c*P[i][k]+s*(x*A[i][k]+y*Bv[i][k]);
    I rr[25],lo[25],cosine[25],shortfall;
    bool separate=true;
    for(int j=0;j<25;j++)if(j!=i){
        I a=cosine[j]=dot(Y,P[j]);
        rr[j]=pos(2-2*a).sqrt();
        lo[j]=point(rr[j].a-rho.b);
        if(omitted[j]){
            if(lo[j].a<=limit) separate=false;
        }else{
            shortfall=shortfall+sq(pos(sep-rr[j]-rho));
            if(shortfall.a>sq(delta).b)return base;
        }
    }
    if(match){
        if(!separate || (z.hi>base && rho.b>U/64))return split();
        return std::max(base,std::min(D[i],z.hi));
    }
    if(!separate || rho.b>U/30)return split();
    V g{};
    I hess,cost,perturb,err[25];
    for(int j=0;j<25;j++)if(i!=j){
        if(lo[j].a<U/3)return split();
        I f=rr[j].inv();
        I f3=sq(f)*f;
        for(int k=0;k<3;k++)g[k]=g[k]+(P[j][k]-cosine[j]*Y[k])*f3;
        I r=rr[j],w=point(D[j]);
        I r0=point(std::min(r.a,2*U));
        I q=point(std::max(sep.a-rho.b,(r0*(1-sq(w)/4).sqrt()-w*(1-sq(r0)/4).sqrt()).a));
        I coeff=point(std::min(rat(2178,1000).b,(r+q).b))/sq(r*q);
        if(omitted[j])err[j]=w*coeff;
        else perturb=perturb+sq(coeff);
    }
    I len=pos(dot(g,g)).sqrt();
    if(len.a<U/1000)return std::max(base,std::min(z.hi,D[i]));
    for(int j=0;j<25;j++)if(omitted[j]&&j!=i){
        I a=dot(g,P[j])/len,r=rr[j],w=point(D[j]);
        I r0=point(std::min(r.a,2*U));
        I q=point(std::max(sep.a-rho.b,(r0*(1-sq(w)/4).sqrt()-w*(1-sq(r0)/4).sqrt()).a));
        I q1=point(std::min(2*U,r.b+w.b));
        I b=a-w*pos(1-sq(a)).sqrt()-sq(w)*pos(a)/2;
        I den=b.a<0?q:q1;
        I fee=a/(sq(r)*r)-b/(sq(den)*den);
        cost=cost+point(std::min(fee.b,err[j].b));
    }
    I deriv,rest;
    for(int j=0;j<25;j++)if(!omitted[j]){
        I r=rr[j],a=dot(g,P[j])/len,t=r.inv();
        deriv=deriv+(1+3*sq(a*t))*sq(t*sq(t));
        rest=point(std::max(rest.b,sq(sq((r-delta).inv())).b));
    }
    I pay=point(std::min((delta*perturb.sqrt()).b,
                        (delta*deriv.sqrt()+3*sq(delta)*rest).b));
    hess=25+161*rho;
    if(len.a>(hess*rho+cost+pay).b)return base;
    if(rho.b<U/1900)return std::max(base,std::min(z.hi,D[i]));
    return split();
}
static void run(){
    int label,n,rad,target;
    check(bool(std::cin>>label>>n>>rad>>target));
    check(n>=1&&n<=12&&rad>0&&rad<800&&target>=2000&&target<=3000);
    delta=rat(rad,10000);
    for(int i=0;i<25;i++){
        int flag; check(bool(std::cin>>flag));check(flag==0||flag==1);
        omitted[i]=flag;D[i]=flag?limit:delta.b;
        for(V* v:{P+i,A+i,Bv+i})for(auto& x:*v){
            Z a,b;check(bool(std::cin>>a>>b));check(-2*U<=a&&b<=2*U&&b-a<=8);x=I(a,b);
        }
    }
    check(std::count(omitted,omitted+25,true)==n);
    for(int i=0;i<25;i++)if(omitted[i])for(int j=0;j<25;j++)if(!omitted[j]){
        I r=pos(2-2*dot(P[i],P[j])).sqrt();
        check(r.a-delta.b>limit);
    }
    for(int step=0;step<30;step++){
        bool changed=false;
        for(int i=0;i<25;i++)if(omitted[i]){
            Z start=step==0 ? 0 : U/20;
            for(int sign:{1,-1})start=inspect(i,{0,limit,-U,U,sign},step==0,start,0);
            start=std::min(start,D[i]);
            if(start<D[i])changed=true;
            D[i]=start;
        }
        I e=sq(delta);
        for(int i=0;i<25;i++)if(omitted[i])e=e+sq(point(D[i]));
        std::cout<<label<<" "<<n<<" "<<rad<<" "<<step<<" "<<visits<<" "<<e.sqrt().b/double(U);
        for(int i=0;i<25;i++)if(omitted[i])std::cout<<" "<<D[i]/double(U);
        std::cout<<std::endl;
        if(e.b<sq(rat(target,10000)).a)return;
        check(changed);
    }
    check(false);
}
}
int main(){cert::run();}
