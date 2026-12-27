#include "face.h"
#include <iostream>
#include <fstream>
#include <iomanip>
#include <ctime>
#ifdef SPEED_AUDIT
#include "audit.h"
#endif
namespace speed {
using Input=curve::InputData<24>;
static_assert(sizeof(Input)==9826*sizeof(int32_t));
struct Proof {
    Mesh mesh;
#ifdef SPEED_AUDIT
    Audit audit;
#endif
    Z bound(const Graph &g,const Input &w,const cert::Range *box,int eps,I beta,const I *lin) {
        I total;
        Harmonics h[300];
        for(auto &row:w.edge)for(int j=0;j<curve::count;j++){
            I v=curve::read(row[j]); check(j>=15||v.a>=0);
        }
        const I two_pi=cert::twopi();
        for(int i=0;i<25;i++){
            total=total+two_pi*curve::read(w.lambda[i]);
            for(int j=0;j<13;j++)for(int k=0;k<24;k++) total=total-sq(curve::read(w.y[j][i][k]))/2;
        }
        double tol=eps*1.e-6;
#ifdef SPEED_AUDIT
        audit.top=cert::guard(cert::Wide(total.b)-(22*beta).a);
#endif
        for(int e=0;e<300;e++){
            auto [i,j,d]=e<69?g.edge[e]:g.other[e-69];
            for(int l=0;l<13;l++){
                cert::Wide t=0;
                for(int r=0;r<24;r++)t+=cert::Wide(w.y[l][i][r])*w.y[l][j][r];
                constexpr int denom=1<<(2*curve::scale-cert::B);
                I z=I(cert::div_lo(t,denom),-cert::div_lo(-t,denom));
                h[e][l]=exact(z);
#ifdef SPEED_AUDIT
                audit.p[e].h[l]=l?z:z+lin[e];
#endif
            }
            h[e][0]=h[e][0]+exact(lin[e]);
            if(e>=69) {
                int arg=0;
                Z u=ceil42(nonedge(h[e],box[e].lo,box[e].hi,tol/150,arg));
#ifdef SPEED_AUDIT
                audit.check_bound(u,audit.pair(e,audit.chord(arg,box[e])));
#endif
                total=total-cert::point(u);
            }
        }
        for(const auto& f:g.face){
            Z u=ceil42(mesh.face(f,h,box,w,tol));
#ifdef SPEED_AUDIT
            check(mesh.sample>-1e89);
            audit.face(u,f,mesh.arg,box,w);
#endif
            total=total-cert::point(u);
        }
        return cert::guard(cert::Wide(total.a)-(22*beta).b);
    }
};
static Proof proof;
void project(std::istream &in){
    int id,eps,b;
    std::string word,key;
    while(in>>key>>id>>word>>b>>eps){
        auto timer=clock();
        Graph g;check(g.parse(word)&&b>=0&&b<=200000&&eps>0&&eps<=2000);
        auto beta=cert::rat(b,100000);
        I lin[300];
        for(int e=0;e<300;e++){
            int h;check(bool(in>>h)&&h>=-200000000&&h<=200000000);
            cert::Wide z=cert::Wide(h)*cert::U;
            I proj(cert::div_lo(z,1000000000),-cert::div_lo(-z,1000000000));
            lin[e]=(-2)*beta*proj;
        }
        Input w;
        std::array<cert::Range,300>box{};
        constexpr int limits[]={0,0,925,1200,1500,1750};
        for(int e=0;e<69;e++){
            int l,h;check(bool(in>>l>>h)&&580<=l&&l<h&&h<=1175);
            box[e]={l,h};
        }
        for(int j=69;j<300;j++){
            int floor=limits[std::min(5,g.other[j-69].d)];
            if(b)box[j]={floor,2000};
            else {
                // Legacy pure-energy trees can also subdivide nonedges.
                int l,h;check(bool(in>>l>>h)&&floor<=l&&l<h&&h<=2000);
                box[j]={l,h};
            }
        }
        check(in.get()=='\n'&&bool(in.read(reinterpret_cast<char*>(&w),sizeof(w))));
        auto& m=proof.mesh;
        m.nodes=m.roots=m.duals=m.stops=m.geometry.evaluations=m.geometry.misses=0;
        Z lower=proof.bound(g,w,box.data(),eps,beta,lin);
        std::cout<<key<<" "<<id<<" "<<b<<" "<<lower<<" "<<eps<<" "<<std::setprecision(10)
             << (b?(243.8127603-lower/double(cert::U))*100000/b:0.)<<" "<<m.nodes<<std::endl;
#ifdef SPEED_AUDIT
        check(proof.audit.top>=lower);
        std::cerr<<key<<" "<<lower<<" "<<proof.audit.top<<" "<<eps<<" "<<double(clock()-timer)/CLOCKS_PER_SEC
                 <<" "<<m.nodes<<" "<<m.roots<<" "<<m.duals<<" "<<m.stops<<" "<<m.geometry.misses<<"\n";
#else
        (void)timer;
#endif
    }
    check(in.eof());
}
}
int main(int argc,char**argv){
    speed::environment();
    cert::check(argc==2);std::ifstream in(argv[1],std::ios::binary);
    cert::check(in.is_open());speed::project(in);
}
