#pragma once
#include "polynomial.h"
namespace speed {

// Global minimizers have circumradius < .5838 by globalplus/support.py.
// The original .607 mode is kept for the earlier, more general applications.
#ifdef N25_SUPPORT
constexpr int face_limit=584;
#else
constexpr int face_limit=607;
#endif

inline D rho(D a,D b,D c){
    // Squared sides
    return 4*a*b-sq(a+b-c)-a*b*c*ratio(1000000,face_limit*face_limit);
}

// Enclose asin on [0,1) by monotonicity of its derivative and
// certified tabulated values at multiples of 2^-15.
struct Asin {
    static constexpr int n=1<<15;
    D value[n], derivative[n];
    Asin() {
        for(int i=0;i<n;i++){
            D x=double(i)/n;
            value[i]=exact(cert::asin_center(cert::point(Z(i)<<(cert::B-15))));
            derivative[i]=(1-sq(x)).root().inv();
        }
    }
    double positive(double x, bool high) const {
        int i=int(x*n); check(i>=0&&i<n-1);
        double h=x-double(i)/n;
        if(high)return fma_u(derivative[i+1].h,h,value[i].h);
        return -fma_u(-derivative[i].l,h,-value[i].l);
    }
    D operator()(D x) const {
        check(x.mag()<1.);
        return {x.l<0?-positive(-x.l,true):positive(x.l,false),
                x.h<0?-positive(-x.h,false):positive(x.h,true)};
    }
};
struct Vertex {
    int code[3]{};
    D angle[3];
    double r;
#ifdef SPEED_JOINT
    D length[3],u[3],v[3],n[3];
#endif
    void set(const Asin &asin,int i,int j,int k){
        code[0]=i; code[1]=j; code[2]=k;
        D y[3],a[3];
        for(int p=0;p<3;p++){
            y[p]=ratio(code[p],1000*Unit);
            a[p]=sq(y[p]);
        }
        r=rho(a[0],a[1],a[2]).h;
        for(int p=0;p<3;p++){
            int u=(p+1)%3,v=(p+2)%3;
            angle[p]=asin((a[u]+a[v]-a[p])/(y[u]*y[v]*(4-a[p]).root()));
#ifdef SPEED_JOINT
            length[p]=y[p];
            this->u[p]=(2-(a[u]+a[v])/2)/(4-a[p]).root();
            this->v[p]=(a[u]-a[v])/(2*y[p]);
            n[p]=(1-sq(this->u[p])-sq(this->v[p])).root();
#endif
        }
    }
};
struct Value {
    double f,r;
#ifdef SPEED_JOINT
    size_t index{};
#endif
};
struct Endpoint {int code; D mu; double q;};
inline Endpoint endpoint(const Span& s,int t){return {s.point(t),s.price(t),s.q.at(t)};}

// One domain of smoothness. Enclose -d^2/dy_i^2 of the angular
// contribution in the basis mu_i, mu_j-mu_i, mu_k-mu_i, mu_i'.
struct Shape {
    D coeff[3][4];
    double kr[3]{};
    bool empty;
    void setup(int i,int j,int k){
        int indices[]={i,j,k};
        D y[3],x[3];
        double dmin=100,rmax=-100;
        for(int t=0;t<3;t++){
            int n=indices[t];
            y[t]={ratio(grid[n],1000).l,ratio(grid[n+1],1000).h};
            x[t]=sq(y[t]);
        }
        for(int t=0;t<8;t++){
            D a=sq(ratio(grid[i+(t&1)],1000));
            D b=sq(ratio(grid[j+((t>>1)&1)],1000));
            D c=sq(ratio(grid[k+(t>>2)],1000));
            // The determinant is concave in each squared side separately.
            dmin=min(dmin,(4*a*b-sq(a+b-c)-a*b*c).l);
            rmax=max(rmax,rho(a,b,c).h);
            // -rho''/2 is multi-affine in the squared sides.
            D s[]={a,b,c};
            for(int p=0;p<3;p++){
                D u=s[p],v=s[(p+1)%3],w=s[(p+2)%3];
                kr[p]=max(kr[p],(2*(3*u-v-w)+ratio(1000000,face_limit*face_limit)*v*w).h);
            }
        }
        for(int t=0;t<3;t++){
            int n=indices[t];
            D s=ratio(grid[n+1]-grid[n],2000);
            rmax=fma_u(kr[t],sq(s).h,rmax);
        }
        empty=rmax<0;
        if(empty)return;
        check(dmin>0);
        D disc(dmin,(4*x[0]*x[1]-sq(x[0]+x[1]-x[2])-x[0]*x[1]*x[2]).h);
        D fac=-disc.root().inv();
        for(int t=0;t<3;t++){
            D r=y[t], a=x[t], b=x[(t+1)%3], c=x[(t+2)%3];
            D z=r*(2*(b+c-a)-b*c)/disc;
            D u=(b+c-a)/(4-a), A=r*u;
            coeff[t][0]=fac*(u+2*a*(b+c-4)/sq(4-a)-A*z);
            coeff[t][1]=fac*(1+(c-b)/a-(r+(b-c)/r)*z);
            coeff[t][2]=fac*(1+(b-c)/a-(r+(c-b)/r)*z);
            coeff[t][3]=2*fac*(A-2*r);
        }
    }
};
struct Geometry {
    Asin asin;
    Shape shape[P][P][P];
#ifdef SPEED_JOINT
    static constexpr int bits=15;
#else
    static constexpr int bits=17;
#endif
    std::unique_ptr<Vertex[]> table=std::make_unique<Vertex[]>(1<<bits);
    uint64_t evaluations=0,misses=0;
    Geometry() {
        for(int i=0;i<P;i++)for(int j=0;j<P;j++)for(int k=0;k<P;k++) shape[i][j][k].setup(i,j,k);
    }
    const Vertex& get(const Endpoint &a,const Endpoint &b,const Endpoint &c) {
        ++evaluations;
        int i=a.code,j=b.code,k=c.code;
        uint64_t key=uint64_t(i)*0xc6a4a7935bd1e995ULL+uint64_t(j)*0x9e3779b97f4a7c15ULL+uint64_t(k)*0x94d049bb133111ebULL;
        Vertex& v=table[key>>(64-bits)];
        if(v.code[0]!=i||v.code[1]!=j||v.code[2]!=k){++misses;v.set(asin,i,j,k);}
        return v;
    }
};
struct Cube {
    int pos[3]{},width[3]={Unit,Unit,Unit};
    Endpoint y[3][2];
    Value value[8];
    double K[3],R[3];
};
#ifdef SPEED_JOINT
#include "extra.h"
#endif
struct Mesh {
    Geometry geometry;
#ifdef SPEED_JOINT
    Extra extra;
#endif
    double best,bound,eps;
#ifdef SPEED_AUDIT
    int arg[3];
    double sample;
#endif
    const Span *s[3];
    uint64_t nodes=0,roots=0,duals=0,stops=0;
    Value seed[P+1][P+1][P+1];
    inline Value eval(const Endpoint& a,const Endpoint& b,const Endpoint& c){
        const Vertex& p=geometry.get(a,b,c);
        Value v{add(add(add(a.q,b.q),c.q),add(add(upper(a.mu,p.angle[0]),upper(b.mu,p.angle[1])),upper(c.mu,p.angle[2]))),p.r};
#ifdef SPEED_JOINT
        double actual=extra.vertex(p,v);
#else
        double actual=v.f;
#endif
        if(v.r>=0)best=max(best,actual);
#ifdef SPEED_AUDIT
        if(v.r>=1.e-8 && actual>sample){sample=actual;arg[0]=a.code;arg[1]=b.code;arg[2]=c.code;}
#endif
        return v;
    }
    inline bool finish(double u) {
        if(u>best+eps)return false;
        bound=max(bound,u);
        return true;
    }
    void visit(const Cube &a){
        ++nodes;
        double rmax=a.value[0].r;
        int ix=0;
        for(int j=1;j<8;j++){
            rmax=max(rmax,a.value[j].r);
            if(a.value[j].f>a.value[ix].f)ix=j;
        }
        double rr=add(a.R[0],add(a.R[1],a.R[2]));
        if(add(rmax,rr)<0)return;
        double mx=a.value[ix].f;
        double t[8],w[3];
        copy_n(a.K,3,w);
#ifdef SPEED_JOINT
        extra.cusps(a,w);
#endif
        double sum=add(w[0],add(w[1],w[2]));
        if(finish(add(mx,sum)))return;
        for(int j=0;j<8;j++)t[j]=a.value[j].f;
#ifdef SPEED_JOINT
        extra.support(a,t);
        ix=int(max_element(t,t+8)-t);
        mx=t[ix];
        if(finish(add(mx,sum)))return;
#endif
        if(a.value[ix].r<0){
            ++duals;
            double theta=1e4;
            for(int j=0;j<8;j++) if(a.value[j].r>=0)
                theta=min(theta,(mx-t[j])/(a.value[j].r-a.value[ix].r));
            check(theta>=0&&theta<=1e4);
            for(int j=0;j<8;j++)t[j]=fma_u(theta,a.value[j].r,t[j]);
            for(int j=0;j<3;j++)w[j]=fma_u(theta,a.R[j],w[j]);
        }
        for(int i=0;i<3;i++)for(int j=0;j<(4>>i);j++) t[j]=arc(t[2*j],t[2*j+1],w[i]);
        if(finish(t[0]))return;
        int m=0;
        if(w[1]>w[0])m=1;
        if(w[2]>w[m])m=2;
#ifdef SPEED_JOINT
        // A negative absolute value can have a moving zero on an axis
        // with zero smooth curvature. Avoid ignoring that axis forever.
        if(extra.negatives && (w[m]<eps/64 || a.width[m]<=2)){
            m=0;
            for(int j=1;j<3;j++)if(a.width[j]>a.width[m])m=j;
        }
#endif
        if(a.width[m]<=1){++stops;bound=max(bound,t[0]);return;}
        Cube b=a;
        b.K[m]=mul(.25,b.K[m]); b.R[m]=mul(.25,b.R[m]); b.width[m]/=2;
        int bit=1<<m;
        Endpoint p=endpoint(*s[m],a.pos[m]+b.width[m]);
        b.y[m][1]=p;
        for(int j=0;j<8;j++)if(j&bit)
            b.value[j]=eval(b.y[0][j&1],b.y[1][(j>>1)&1],b.y[2][j>>2]);
        visit(b);
        b.pos[m]+=b.width[m];
        b.y[m][0]=p; b.y[m][1]=a.y[m][1];
        for(int j=0;j<8;j++)if(j&bit){b.value[j-bit]=b.value[j];b.value[j]=a.value[j];}
        visit(b);
    }
    double face(const Face& f,const Harmonics* h,const cert::Range *box,const curve::InputData<24>& w,double tol){
        best=-1e90; bound=-1000; eps=tol;
#ifdef SPEED_AUDIT
        sample=-1e90;
#endif
        Span spans[3][P];
        Endpoint ends[3][P][2];
        int start[3]={P,P,P},end[3]{};
        for(int i=0;i<3;i++){
            int e=f.e[i];
            D lambda=(w.lambda[f.i[(i+1)%3]]+w.lambda[f.i[(i+2)%3]])*0x1p-26;
            for(int j=0;j<P;j++){
                int a=max(grid[j],box[e].lo),b=min(grid[j+1],box[e].hi);
                if(a>=b)continue;
                spans[i][j].setup(h[e],j,a,b,w.edge[e],lambda,f.sign[i]);
                ends[i][j][0]=endpoint(spans[i][j],0);
                ends[i][j][1]=endpoint(spans[i][j],Unit);
                start[i]=min(start[i],j); end[i]=j+1;
            }
        }
        for(auto& row:seed)for(auto& block:row)for(auto &v:block)v.f=-1e100;
        // Visit the central knot intervals first for an early incumbent.
        constexpr int order[]={4,3,5,6,2,7,1,8,0,9,10,11,12,13};
        for(int i:order)if(i>=start[0]&&i<end[0])
        for(int j:order)if(j>=start[1]&&j<end[1])
        for(int k:order)if(k>=start[2]&&k<end[2]){
            Shape &z=geometry.shape[i][j][k];
            if(z.empty)continue;
            ++roots;
            s[0]=&spans[0][i]; s[1]=&spans[1][j]; s[2]=&spans[2][k];
            Cube a;
            const int which[3]={i,j,k};
#ifdef SPEED_JOINT
            double extra_curv[3];
            extra.curvature(z,i,j,k,extra_curv);
#endif
            for(int t=0;t<3;t++){
                auto &u=*s[t]; auto &c=z.coeff[t];
                D r=u.range;
                double v=add(add(upper(c[0],r),upper(c[1],s[(t+1)%3]->range-r)),
                             add(upper(c[2],s[(t+2)%3]->range-r),upper(c[3],u.slope)));
#ifdef SPEED_JOINT
                v=add(v,extra_curv[t]);
#endif
                a.K[t]=max(0.,add(u.q.K,upper(u.h2,v)));
                a.R[t]=mul(z.kr[t],2*u.h2.h);
                a.y[t][0]=ends[t][which[t]][0]; a.y[t][1]=ends[t][which[t]][1];
            }
            for(int t=0;t<8;t++){
                int x=t&1,y=(t>>1)&1,w=t>>2;
                Value& v=seed[i+x][j+y][k+w];
                if(v.f==-1e100)v=eval(a.y[0][x],a.y[1][y],a.y[2][w]);
                a.value[t]=v;
            }
            visit(a);
        }
        return bound;
    }
};
}
