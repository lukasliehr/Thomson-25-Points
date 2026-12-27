// Directed comparison for one edge slab on map 59 or map 60. No floating-point optimizer in the proof.
// The ordinary triangle proof follows consistency/proof.h. The additional function
// here is the signed sum of absolute values from a system of exact angular identities.
#include "../../consistency/proof.h"
#include <iostream>
namespace cert {
using curve::Rates;
struct Line { Z c{},s[3]{},r[3]{}; bool negative{}; };
struct Check {
    Proof orig;
    curve::Cells rows[3];
    std::vector<Line> lines[F];
    Z charge{};
    void read(const Graph& g, std::istream& in) {
        int n; check(bool(in>>n) && n>=0 && n<=F);
        auto get=[&](){ Z z; check(bool(in>>z) && -U<=z && z<=U); return z; };
        for(int w=0;w<n;w++){
            int h; check(bool(in>>h) && h>=0 && h<F);
            Z a[N],b[E];
            I cost;
            for(Z& x:a){ x=get(); cost=cost+twopi()*point(x); }
            for(Z& d:b)d=get();
            for(int f=0;f<F;f++){
                const auto& t=g.face[f];
                Line z;
                z.negative=h==f; z.c=get(); cost=cost+point(z.c);
                for(int j=0;j<3;j++){
                    z.s[j]=a[t.i[(j+1)%3]]+a[t.i[(j+2)%3]];
                    z.r[j]=t.sign[j]*b[t.e[j]];
                }
                lines[f].push_back(z);
            }
            charge=guard(Wide(charge)+cost.mag());
        }
    }

    // One affine upper bound for each absolute value over the entire box.
    static void capline(const Line& line,const std::array<const Side*,3>& x,const Geometry& z,
                        I& val,I* cs,I* cr,Z& slack){
        I l=point(line.c);
        Z width=0;
        for(int j=0;j<3;j++){
            l=l+point(line.s[j])*z.angle[j]+point(line.r[j])*x[j]->m;
            width=guard(Wide(width)+(point(line.s[j])*(z.ga[j][j]-z.angle[j])).mag()
                                  +(point(line.r[j])*x[j]->h).mag());
        }
        // The radius includes all midpoint rounding.
        const Z u=l.a, r=guard(Wide(width)+l.b-l.a);
        Z d=(u<0?-1:1)*U;
        if(line.negative)d=-d;
        else if(std::abs(u)<r){
            d=div_lo(Wide(u)*U,r);
            // At either endpoint of the scalar interval, the affine bound
            // |u|+slack+d(z-u) must dominate |z|.
            Z q=down(Wide(d)*r);
            Z m=std::max(std::abs(u+r)-q,std::abs(u-r)+q+1);
            slack=guard(Wide(slack)+m-std::abs(u));
        }
        val=val+point(line.negative?-std::abs(u):std::abs(u))+point(d)*(l-point(u));
        for(int j=0;j<3;j++){
            cs[j]=cs[j]+point(d)*point(line.s[j]);
            cr[j]=cr[j]+point(d)*point(line.r[j]);
        }
    }

    // Upper-bound the score after deleting all new terms. Each face and each
    // nonedge is allowed its own sample, as in the actual separate maxima.
    Z old{};
    Z sample(Dyad* t[3], const Poly* p[3], const Rates m[3]){
        for(int j=0;j<3;j++)rows[j].start(*t[j],*p[j],m[j]);
        Z best=-1000*U;
        int idx[3]={};
        auto offer=[&](int n,int a,int b,int c){
            if(a<0||b<0||c<0||a>=n||b>=n||c>=n)return;
            std::array<const Side*,3>x{rows[0].get(a+n),rows[1].get(b+n),rows[2].get(c+n)};
            Geometry z(x);
            if(z.discarded||z.split||!z.seed)return;
            I v;
            for(int j=0;j<3;j++)v=v+x[j]->q+x[j]->mu*z.angle[j];
            if(v.a>best){best=v.a;idx[0]=a;idx[1]=b;idx[2]=c;}
        };
        for(int i=0;i<16;i++)for(int j=0;j<16;j++)for(int k=0;k<16;k++)offer(16,i,j,k);
        check(best>-1000*U);
        for(int n=32;n<=1024;n*=2){
            for(int& i:idx)i*=2;
            for(int rep=0;rep<4;rep++){
                int a=idx[0],b=idx[1],c=idx[2];
                for(int i=-2;i<=2;i++)for(int j=-2;j<=2;j++)for(int k=-2;k<=2;k++)
                    offer(n,a+i,b+j,c+k);
            }
        }
        return best;
    }

    Z face(int f,Dyad* t[3],const Poly* p[3],const Rates m[3],Z eps){
        for(int j=0;j<3;j++)rows[j].start(*t[j],*p[j],m[j]);
        Z best=-1000*U;
        auto visit=[&](auto &visit,std::array<unsigned,3> code)->void{
            orig.visits++;
            std::array<const Side*,3>x;
            for(int j=0;j<3;j++){
                check(code[j]>0&&code[j]<(1u<<18));
                x[j]=rows[j].get(code[j]);
            }
            Geometry z(x);
            if(z.discarded)return;
            Z w[3]; int ix=0;
            if(!z.split){
                I v,cs[3],cr[3]; Z extra=0;
                for(auto& line:lines[f])capline(line,x,z,v,cs,cr,extra);
                I mu[3];
                for(int j=0;j<3;j++)mu[j]=x[j]->imu+cs[j];
                for(int i=0;i<3;i++){
                    int j=(i+1)%3,k=(i+2)%3;
                    v=v+x[i]->q+x[i]->mu*z.angle[i];
                    I y=mu[i]*z.g[i][0]+(mu[j]-mu[i])*z.g[i][1]+(mu[k]-mu[i])*z.g[i][2];
                    I g=x[i]->dq+x[i]->h*(x[i]->dmu*z.ga[i][i]+y+cr[i]);
                    w[i]=g.mag(); extra=guard(Wide(extra)+w[i]);
                }
                if(z.seed||extra<=eps)best=std::max(best,v.b);
                Z bound=guard(Wide(v.b)+extra);
                if(bound<=best+eps)return;
                if(*std::max_element(code.begin(),code.end())>=(1u<<17)){best=std::max(best,bound);return;}
            }else for(int i=0;i<3;i++)w[i]=x[i]->h.mag();
            for(int i=1;i<3;i++)if(w[i]>w[ix])ix=i;
            code[ix]*=2; visit(visit,code);++code[ix];visit(visit,code);
        };
        visit(visit,{1,1,1});
        return guard(Wide(best)+eps);
    }

    Z bound(const Graph &g,const curve::InputData<24> &w,const Range B[300],Z eps){
        I total=-point(charge); Poly p[300]; I C[25];
        for(int j=0;j<25;j++){
            C[j]=curve::read(w.lambda[j]);total=total+twopi()*C[j];
            for(int l=0;l<13;l++)for(int r=0;r<24;r++)total=total-sq(curve::read(w.y[l][j][r]))/2;
        }
        old=guard(Wide(total.b)+charge);
        for(int e=0;e<300;e++){
            auto [i,j,d]=e<69?g.edge[e]:g.other[e-69];
            for(int l=0;l<13;l++){
                Wide t=0;for(int r=0;r<24;r++)t+=Wide(w.y[l][i][r])*w.y[l][j][r];
                constexpr int denom=1<<(2*curve::scale-cert::B);
                p[e].h[l]=I(div_lo(t,denom),-div_lo(-t,denom));
            }
            if(e>=69){
                auto& pool=orig.pool(B[e]);
                total=total-point(orig.nonedge(pool,p[e],eps/150));
                Z best=-1000*U;
                for(int k=1024;k<2048;k++){
                    auto& [seg,b]=pool.get(k);
                    best=std::max(best,p[e].eval(b,seg).first.a);
                }
                check(best>-1000*U); old=guard(Wide(old)-best);
            }
        }
        for(int h=0;h<F;h++){
            const auto& f=g.face[h];
            Rates m[3];const Poly *polys[3];Dyad *t[3];
            for(int i=0;i<3;i++){
                int e=f.e[i];polys[i]=p+e;t[i]=&orig.pool(B[e]);
                m[i].setup(w.edge[e],C[f.i[(i+1)%3]]+C[f.i[(i+2)%3]],f.sign[i]);
            }
            old=guard(Wide(old)-sample(t,polys,m));
            total=total-point(face(h,t,polys,m,eps));
            if(h%5==4)std::cerr<<"faces "<<h+1<<" visits "<<orig.visits<<std::endl;
        }
        return total.a;
    }
};
static Check proof;
int run(int argc,char**argv){
    check(argc==4);
    Graph g;check(g.parse(argv[1]));check(g.edge[0].i==0&&g.edge[0].j==1);
    Range box[300];
    int l=std::stoi(argv[2]);
    check(580<=l&&l<1175);
    box[0].lo=l;
    constexpr int limits[]={0,0,925,1200,1500,1750};
    for(int e=69;e<300;e++)box[e]={limits[std::min(5,g.other[e-69].d)],2000};
    int eps=std::stoi(argv[3]);check(1<=eps&&eps<=2000);
    curve::InputData<24> w;
    check(bool(std::cin.read(reinterpret_cast<char*>(&w),sizeof(w))));
    proof.read(g,std::cin);std::cin>>std::ws;check(std::cin.eof());
    auto m=proof.bound(g,w,box,U*eps/1000000);
    std::cout<<m<<" "<<proof.orig.visits<<" "<<proof.charge<<" "<<proof.old<<std::endl;
    return Wide(10000000)*m>Wide(2438127603)*U?0:1;
}
}
int main(int argc,char**argv){return cert::run(argc,argv);}
