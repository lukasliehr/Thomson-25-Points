#define main first_main
#include "secant.cpp"
#undef main

struct Factor{
    I W,U,D,G;
    Factor(I r,I u){
        I w=(r+u)/2, z=sq(r-u)/sq(r+u);
        W=w; U=w*(1+3*z)/(1-z); D=(3+z)/(w*(1-z));
        G=w*((2+z+sq(z))/(1-z)-sq(w)*(1-sq(z))/4);
        cap(D,2*(inv(r)+inv(u)-inv(r+u)));
        I r0=r.l,r1=r.h,u0=u.l,u1=u.h;
        cap(D,{(2*(inv(r1)+inv(u1)-inv(r1+u1))).l,(2*(inv(r0)+inv(u0)-inv(r0+u0))).h});
        cap(G,w*(2-sq(w)/4)+w*((3*z+sq(z))/(1-z)+sq(w*z)/4));
        if(w.h<1.6){
            I g0=I(w.l)*(2-sq(I(w.l))/4),g1=I(w.h)*(2-sq(I(w.h))/4);
            cap(G,I(g0.l,g1.h)+w*((3*z+sq(z))/(1-z)+sq(w*z)/4));
        }
    }
};

bool farther(Geo g,Src p,Src q,bool other){
    if(other){q.y=-q.y;q.B=-q.B;}
    I rhs=g.a*sq(g.k)*sq(widen(force,force));
    I l2=sq(p.x-q.x)+sq(p.y-q.y)+sq(p.z-q.z);
    I df=sq(p.A-q.A)+sq(p.B-q.B);
    if(df.h<(rhs*p.D*q.D*l2).l)return true;
    I t1=sq(p.r/p.t),t2=sq(q.r/q.t),tt=t1*t2;
    rhs=rhs*root((1+sq(sq(t1)))*(1+sq(sq(t2))))/2;
    I s=g.s,c=g.c,X=(p.x+q.x)/2,Y=(p.y+q.y)/2,Z=(p.z+q.z)/2;
    I m2=sq(X)+sq(Y)+sq(Z);
    cap(m2,1-l2/4);
    if(m2.l<=0)return false;
    Factor f(p.r,q.r),h(p.t,q.t);
    I ta=1-(sq(p.r)+sq(q.r))/4,tb=1-(sq(p.t)+sq(q.t))/4;
    I ka=c*X-s*Z,kb=c*X+s*Z;
    I U=f.U,V=tt*h.U,du=f.D,dv=tt*h.D,A=du*ka+dv*kb,D=du*ka-dv*kb;
    I L=c*(U-V)+s*A,R=c*D-s*(U+V);
    I yy=sq(Y);
    Vec M{-R*Y,R*X-L*Z,L*Y};
    I c1=f.G-tt*h.G;
    cap(M.y,c1-(1-m2+yy)*(du-dv));
    cap(M.y,c1-(1-sq(X)-sq(Z))*(du-dv));
    cap(M.y,-ta*U+tb*V+sq(ka)*du-sq(kb)*dv);
    Vec N{(U-V)*Z-c*yy*(du-dv),Y*D,s*yy*(du+dv)-(U-V)*X};
    rhs=rhs*m2;
    I B1=rhs-norm2(M),B2=rhs-norm2(N),B3=dot(M,N);
    return B1.l>0&&B2.l>0&&(B1*B2).l>sq(B3).h;
}
bool visit2(Box box,I k,int depth,bool sample,double& mass){
    visits++;maxdepth=max(maxdepth,depth);
    if(visits%10000000==0)fprintf(stderr,"visited %lld in %.2fs\n",visits,clock()*1./CLOCKS_PER_SEC);
    if(visits>limit)return false;
    for(int j=2;j<=4;j++){box[1].h=min(box[1].h,box[j].h);box[j].l=max(box[1].l,box[j].l);}
    if(box[1].l>box[1].h)return true;
    I a=box[0],s=a/2,c=root(1-sq(s));
    Geo g{a,s,c,1-sq(a)/2,k};
    Src p,q;
    if(!p.build(g,box[1],box[2],false)||!q.build(g,box[3],box[4],false))return true;
    if((farther(g,p,q,false)||test(g,p,q,false))&&
       (farther(g,p,q,true)||test(g,p,q,false,true)))return true;
    int j=0;double best=0;
    for(int i=0;i<5;i++){
        double score=box[i].wid()*(i?1./box[i].mid():.8);
        if(score>best)best=score,j=i;
    }
    if(depth>=90){
        for(I x:box)fprintf(stderr,"[%.9f,%.9f] ",x.l,x.h);
        fprintf(stderr,"failed\n");return false;
    }
    I t=box[j];double m=t.mid();
    if(sample){
        mass=1+2*mass;
        if(rand()&1)box[j].h=m;else box[j].l=m;
        return visit2(box,k,depth+1,true,mass);
    }
    box[j].h=m;
    if(!visit2(box,k,depth+1,false,mass))return false;
    box[j].l=m;box[j].h=t.h;
    return visit2(box,k,depth+1,false,mass);
}
#ifndef ELL_FAR_LIB
int main(int argc,char**argv){
    double a=atof(argv[1]),b=atof(argv[2]),k=atof(argv[3]);force=atof(argv[4]);int n=atoi(argv[5]);if(argc>6)limit=atoll(argv[6]);
    I d=widen(.925,2);d.h=2;
    double m=0,sum=0,sqsum=0;bool ok=true;
    for(int i=0;i<max(1,n);i++){
        m=1;if(!visit2(Box{widen(a,b),d,d,d,d},widen(k,k),0,n>0,m)){ok=false;break;}
        sum+=m;sqsum+=m*m;
    }
    printf("%.4f %.4f %.5f %.5f %s maxdepth %d visits %lld time %.3f",a,b,k,force,ok?(n?"sample":"proved"):"unfinished",maxdepth,visits,clock()*1./CLOCKS_PER_SEC);
    if(n)printf(" %.5g +/- %.5g",sum/n,sqrt(sqsum)/n); puts("");
    return ok ? 0 : 1;
}
#endif
