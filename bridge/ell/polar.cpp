#define ELL_FAR_LIB
#include "far.cpp"
#undef main
#include <random>
static std::mt19937_64 gen(1337);
bool polar(Src& p,Geo g,I r,I w,I floor,bool left){
    I a=g.a,s=g.s,c=g.c;
    I t1=1-sq(r)/2;
    I m=root(1-sq(t1));
    I h=sq(w),k=m*(1-2*h);
    I x=s*t1+c*k;
    I t2=sq(r)+2*a*x;
    if(!cap(t2,{sq(floor).l,4}))return false;
    I t=root(t2);
    if(!p.build(g,r,t,false))return false;
    I y=2*m*w*root(1-h),z=c*t1-s*k;
    cap(p.x,x);
    cap(p.z,z);
    cap(p.y,y);
    p.B=p.y*(p.u-p.v);
    cap(p.A,k*p.u-(g.t*k+a*c*t1)*p.v);
    return true;
}
bool visit3(Box box,I k,int depth,bool sample,double& mass){
    visits++;maxdepth=max(maxdepth,depth);
    if(visits%10000000==0)fprintf(stderr,"visited %lld in %.2fs\n",visits,clock()*1./CLOCKS_PER_SEC);
    if(visits>limit)return false;
    box[1].h=min(box[1].h,box[3].h);box[3].l=max(box[3].l,box[1].l);
    if(box[1].l>box[1].h)return true;
    I a=box[0],s=a/2,c=root(1-sq(s));
    Geo g{a,s,c,1-sq(a)/2,k};
    Src p,q;
    if(!polar(p,g,box[1],box[2],box[1],true)||!polar(q,g,box[3],box[4],box[1],false))return true;
    if((farther(g,p,q,false)||test(g,p,q,false))&&
       (farther(g,p,q,true)||test(g,p,q,false,true)))return true;
    int j=0;double best=0;
    for(int i=0;i<5;i++){
        double score=box[i].wid()*(i==0?.66:(i&1)?1./box[i].mid():.16+1.35*box[i].mid());
        if(score>best)best=score,j=i;
    }
    if(depth>=90){
        for(I x:box)fprintf(stderr,"[%.9f,%.9f] ",x.l,x.h);
        fprintf(stderr,"failed\n");return false;
    }
    I t=box[j];double m=t.mid();
    if(sample){
        mass=1+2*mass;
        if(gen()&1)box[j].h=m;else box[j].l=m;
        return visit3(box,k,depth+1,true,mass);
    }
    box[j].h=m;
    if(!visit3(box,k,depth+1,false,mass))return false;
    box[j].l=m;box[j].h=t.h;
    return visit3(box,k,depth+1,false,mass);
}
int main(int argc,char**argv){
    double a=atof(argv[1]),b=atof(argv[2]),k=atof(argv[3]);force=atof(argv[4]);int n=atoi(argv[5]);if(argc>6)limit=atoll(argv[6]);
    I d=widen(.925,2);d.h=2;
    double m=0,sum=0,sqsum=0;bool ok=true;
    for(int i=0;i<max(1,n);i++){
        m=1;if(!visit3(Box{widen(a,b),d,I(0,1),d,I(0,1)},widen(k,k),0,n>0,m)){ok=false;break;}
        sum+=m;sqsum+=m*m;
    }
    printf("%.4f %.4f %.5f %.5f %s maxdepth %d visits %lld time %.3f",a,b,k,force,ok?(n?"sample":"proved"):"unfinished",maxdepth,visits,clock()*1./CLOCKS_PER_SEC);
    if(n)printf(" %.5g +/- %.5g",sum/n,sqrt(sqsum)/n); puts("");
    return ok ? 0 : 1;
}
