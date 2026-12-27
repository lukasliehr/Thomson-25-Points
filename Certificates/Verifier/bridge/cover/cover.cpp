// Cover the unit ball (or its positive first half) by verified quartic
// inequalities. Same tensor and plane format as wide/cover.cpp.
// The ordering of the tests is a heuristic. Only a strictly positive
// lower bound, a domain cut, or two closed children can finish a box.
#include <algorithm>
#include <array>
#include <atomic>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <thread>
#include <vector>
namespace {
constexpr int n=7, n2=49, n3=343, n4=2401;
using Vec=std::array<double,n>;
using Line=std::array<double,n+1>;
struct Poly {
    double f,g[n],H[n2],T[n3],F[n4],quad[n2];
};
struct Box { Vec c,h; };
struct Affine { double v; Vec g; };
struct Stats {
    long visits=0, lines=0, outside=0, tests=0, blended=0, done=0;
    std::vector<long> used;
};
static double radius,width;
static bool quick;
static int normal;
struct Site { Vec a,b; double op; };
static std::array<Site,25> sites;
static std::vector<Poly> ps;
static std::vector<Line> lines;
static std::mutex lock;
static std::vector<std::array<double,9>> failures;
static std::atomic<int> missed{0};
constexpr double pad=2e-8;

// For t=w/.49 on this box, bound the two components of each weak
// displacement and add the largest possible stiff contribution.
// The product constraint in the closest chart then implies |z| < .487.
static bool dispersed(const Box& z, double room) {
    for (const Site& p:sites) {
        double x=0,y=0,u=0,v=0;
        for(int i=0;i<n;++i) {
            x+=p.a[i]*z.c[i];y+=p.b[i]*z.c[i];
            u+=std::abs(p.a[i])*z.h[i];v+=std::abs(p.b[i])*z.h[i];
        }
        x=std::abs(x)+u;y=std::abs(y)+v;
        if(.49*(std::sqrt(x*x+y*y)+p.op*room)>.405-1e-6)return false;
    }
    return true;
}

inline double minbox(const Affine& z) {
    double v=z.v;
    for(double a:z.g) v-=std::abs(a);
    return v;
}
// Both affine functions are <=0 for a counterexample. A positive
// convex combination on the whole box excludes it. The optimal
// combination is at an endpoint or a zero of a gradient component.
inline bool combine(const Affine& a,const Affine& b) {
    if(std::max(a.v,b.v)<pad) return false;
    for(int j=0;j<n;++j) if(a.g[j]*b.g[j]<0) {
        double t=a.g[j]/(a.g[j]-b.g[j]);
        if(!(0<t && t<1)) continue;
        double u=1-t, v=u*a.v+t*b.v;
        for(int i=0;i<n;++i) v-=std::abs(u*a.g[i]+t*b.g[i]);
        if(v>pad) return true;
    }
    return false;
}
// For |d_i|<=h_i, q(c+d) >= v + sum g_i d_i/h_i.
// Contract the Taylor tensors only once. The fourth order loss uses
// 2 h_i h_j h_k h_l <= h_i^2 h_j^2 + h_k^2 h_l^2.
static Affine bound(const Poly& p,const Box& z,Vec& cost) {
    const auto &c=z.c, &h=z.h;
    alignas(64) double t[n3]={}, h4[n2]={}, h3[n2]={}, g4[n]={},g3[n]={},g2[n]={};
    for(int i=0;i<n;++i)
        for(int j=0;j<n3;++j) t[j]+=c[i]*p.F[i*n3+j];
    for(int i=0;i<n;++i)
        for(int j=0;j<n2;++j) {
            h4[j]+=c[i]*t[i*n2+j];
            h3[j]+=c[i]*p.T[i*n2+j];
        }
    for(int i=0;i<n;++i)
        for(int j=0;j<n;++j) {
            g4[j]+=c[i]*h4[i*n+j];
            g3[j]+=c[i]*h3[i*n+j];
            g2[j]+=c[i]*p.H[i*n+j];
        }
    Affine a{};
    a.v=p.f;
    for(int i=0;i<n;++i) {
        a.v+=c[i]*(p.g[i]+g2[i]*.5+g3[i]/6+g4[i]/24);
        double g=(p.g[i]+g2[i]+g3[i]*.5+g4[i]/6)*h[i];
        double d=(p.H[i*n+i]+h3[i*n+i]+.5*h4[i*n+i])*(.5*h[i]*h[i]);
        double off=0, third=0, fourth=0;
        for(int j=0;j<n;++j) {
            int k=i*n+j;
            if(i!=j) off+=std::abs(p.H[k]+h3[k]+.5*h4[k])*h[j];
            double t3=0;
            for(int m=0;m<n;++m) t3+=std::abs(t[k*n+m]+p.T[k*n+m])*h[m];
            third+=t3*h[j];
            fourth+=p.quad[k]*h[j]*h[j];
        }
        double r2=off*h[i],r3=third*h[i]/6,r4=fourth*h[i]*h[i]/24;
        a.v-=.5*r2+r3+r4;
        // A tangent to the positive diagonal part. The other
        // diagonal terms are bounded directly on [-1,1].
        if(d>0) {
            double u=std::clamp(-g/(2*d),-1.,1.);
            a.v-=d*u*u;
            g+=2*d*u;
        } else a.v+=d;
        a.g[i]=g;
        cost[i]=std::abs(g)+r2+3*r3+4*r4+std::max(0.,-d);
    }
    return a;
}
static Affine support(const Box& z, const Line* l, double u) {
    // |t|^2 - 1 + 2u(a.t-b/R) - u^2 <= 0. Take the tangent
    // at the minimizer of this quadratic on the current box.
    Affine p{};
    p.v=-1-u*u-(l?2*u*(*l)[n]/radius:0.);
    for(int i=0;i<n;++i) {
        double k=l?u*(*l)[i]:0.;
        double t=std::clamp(-k,z.c[i]-z.h[i],z.c[i]+z.h[i]);
        p.v+=2*(t+k)*z.c[i]-t*t;
        p.g[i]=2*(t+k)*z.h[i];
    }
    return p;
}
static bool cover(Box& z, int depth, const std::vector<int>& rows, int hint, Stats& st) {
    if(missed>=400) return false;
    st.visits++;
    double q=0,mx=0;
    for(int i=0;i<n;++i) {
        double x=std::max(0.,std::abs(z.c[i])-z.h[i]); q+=x*x;
        mx=std::max(mx,z.h[i]);
    }
    if(q>1+pad) {st.outside++;return true;}
    double room=std::sqrt(std::max(0.,1-q));
    int near=-1;
    double bestline=0;
    std::vector<int> active;
    active.reserve(rows.size());
    for(int j:rows) {
        const Line& l=lines[j];
        double v=-l[n]/radius,h=0;
        for(int i=0;i<n;++i){v+=l[i]*z.c[i];h+=std::abs(l[i])*z.h[i];}
        if(v-h>room+pad) {st.lines++;return true;}
        if(v+h>0) active.push_back(j);  // dropping other lines only weakens the test
        if(v>bestline){bestline=v;near=j;}
    }
    Affine ball=support(z,nullptr,0);
    Affine border=ball;
    if(near>=0) {
        const Line& l=lines[near];
        double u=std::min(bestline,1.);
        for(int j=0;j<3;++j) {
            double val=-l[n]/radius-u, d=1;
            for(int i=0;i<n;++i){
                double a=-u*l[i], b=std::clamp(a,z.c[i]-z.h[i],z.c[i]+z.h[i]);
                val+=l[i]*b;
                if(a==b) d+=l[i]*l[i];
            }
            u=std::clamp(u+val/d,0.,1.);
        }
        border=support(z,&l,u);
        if(minbox(border)>pad) {st.lines++;return true;}
    }
    double top=-1e300;
    Vec costs{};
    int next=0;
    const int count=int(ps.size());
    // On large boxes start with the few broad certificates. A child
    // may use any certificate, whether or not its parent saw it.
    int ntest=depth<20?2:depth<27?4:depth<32?10:count;
    ntest=std::min(ntest,count);
    Affine strongest{};
    int eligible=-1;
    for(int m=-1;m<ntest;++m) {
        if((m==-1&&hint<0)||m==hint) continue;
        int j=m<0?hint:m;
        if(j>=normal) {
            if(eligible<0) eligible=dispersed(z,room);
            if(!eligible) continue;
        }
        Vec cost;
        Affine a=bound(ps[j],z,cost); st.tests++;
        double lo=minbox(a);
        if(lo>pad) {st.done++;st.used[j]++;return true;}
        if((a.v>0 && (combine(a,ball)||(near>=0&&combine(a,border)))) ||
           (top>-1e200 && combine(a,strongest))) {
            st.blended++;st.used[j]++;return true;
        }
        if(lo>top){top=lo;strongest=a;next=j;costs=cost;}
    }
    if(mx<width || depth>=100) {
        ++missed;
        std::lock_guard<std::mutex> l(lock);
        std::array<double,9> row{};
        std::copy(z.c.begin(),z.c.end(),row.begin());
        row[7]=mx;row[8]=top;
        failures.push_back(row);
        return false;
    }
    int s=0;double score=-1;
    for(int i=0;i<n;++i) if(z.h[i]>=.5*mx && costs[i]+.0001*z.h[i]>score) {
        score=costs[i]+.0001*z.h[i];s=i;
    }
    Box child=z;child.h[s]*=.5;child.c[s]-=child.h[s];
    bool ok=cover(child,depth+1,active,next,st);
    if(!ok && quick)return false;
    child.c[s]=z.c[s]+child.h[s];
    return cover(child,depth+1,active,next,st) && ok;
}
}
int main(int argc,char** argv){
    if(argc!=4 || FLT_EVAL_METHOD!=0 || std::fegetround()!=FE_TONEAREST) return 2;
    FILE* f=std::fopen(argv[1],"rb"); double hd[7];
    if(!f || fread(hd,8,7,f)!=7 || hd[0]!=n) return 3;
    normal=hd[6];
    radius=hd[1];width=hd[4];quick=hd[5]<0;
    int J=hd[2],M=hd[3],threads=std::abs(hd[5]),fold=std::atoi(argv[3]);
    if(!(J>=0 && M>0 && threads>0 && radius>.3 && radius<.6 && width>0 && (fold==1||fold==0)))return 4;
    if(!(normal>0 && normal<=M))return 4;
    lines.resize(J);ps.resize(M);
    if(normal<M) for(auto& site:sites) {
        if(fread(site.a.data(),8,n,f)!=n||fread(site.b.data(),8,n,f)!=n||fread(&site.op,8,1,f)!=1)return 10;
        for(double x:site.a)if(!(std::abs(x)<2))return 11;
        for(double x:site.b)if(!(std::abs(x)<2))return 11;
        if(!(site.op>0 && site.op<1.01))return 11;
    }
    for(auto& row:lines) {
        if(fread(row.data(),8,n+1,f)!=n+1)return 5;
        for(double v:row)if(!(std::abs(v)<16))return 6;
    }
    for(auto& p:ps){
        if(fread(&p.f,8,1,f)!=1||fread(p.g,8,n,f)!=n||fread(p.H,8,n2,f)!=n2||
           fread(p.T,8,n3,f)!=n3||fread(p.F,8,n4,f)!=n4)return 7;
        double sum=std::abs(p.f);
        for(double x:p.g)sum+=std::abs(x);
        for(double x:p.H)sum+=std::abs(x);
        for(double x:p.T)sum+=std::abs(x);
        for(double x:p.F)sum+=std::abs(x);
        if(!(sum<10000))return 8;
        for(int i=0;i<n2;++i){
            p.quad[i]=0;for(int j=0;j<n2;++j)p.quad[i]+=std::abs(p.F[i*n2+j]);
        }
    }
    std::fclose(f);
    std::vector<Box> todo(1);
    todo.front().c.fill(0);todo.front().h.fill(1);
    if(fold){todo.front().c[0]=.5;todo.front().h[0]=.5;}
    for(int lev=fold;lev<14;++lev){
        int i=lev%n;std::vector<Box> more;
        for(auto b:todo){b.h[i]*=.5;b.c[i]-=b.h[i];more.push_back(b);b.c[i]+=2*b.h[i];more.push_back(b);}
        todo.swap(more);
    }
    std::vector<int> all;for(int i=0;i<J;++i)all.push_back(i);
    std::atomic<int> task{0},failed{0};
    std::vector<Stats> stats(threads);std::vector<std::thread> pool;
    for(int k=0;k<threads;++k)pool.emplace_back([&,k]{
        Stats& st=stats[k];st.used.assign(M,0);
        for(int j;(j=task++)<int(todo.size());)if(!cover(todo[j],14,all,-1,st))++failed;
    });
    for(auto& t:pool)t.join();
    Stats s; s.used.assign(M,0);
    for(auto& a:stats){
        s.visits+=a.visits;s.tests+=a.tests;s.lines+=a.lines;s.outside+=a.outside;
        s.done+=a.done;s.blended+=a.blended;
        for(int j=0;j<M;++j)s.used[j]+=a.used[j];
    }
    printf("boxes %ld outside %ld lines %ld single %ld combined %ld tests %ld open %d\n",
           s.visits,s.outside,s.lines,s.done,s.blended,s.tests,missed.load());
    printf("used");for(long a:s.used)printf(" %ld",a);printf("\n");
    FILE* out=fopen(argv[2],"wb");if(!out)return 9;
    for(auto& row:failures)fwrite(row.data(),8,9,out);
    fclose(out);
    return failed?1:0;
}
