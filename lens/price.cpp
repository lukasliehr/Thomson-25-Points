#include "../cells/enclose.h"
#include <iostream>
#include <fstream>
#include <iomanip>
#include <array>
namespace cert {
static I lin[300];
static unsigned ctr;
struct Projected:Poly {
    const unsigned e=ctr++;
    std::pair<I,I> eval(const Basis& x,const Segment& s) const {
        auto [v,d]=Poly::eval(x,s);
        return {v+lin[e]*x.p[1][0],d-s.h*s.d*lin[e]};
    }
};
}
#define Poly Projected
#include "../consistency/proof.h"
#undef Poly
namespace cert{
static curve::Verifier proof;
void project(std::istream &in){
    int id,eps,b;
    std::string word,key;
    while(in>>key>>id>>word>>b>>eps){
        Graph g;check(g.parse(word)&&b>0&&b<=200000&&eps>0&&eps<=2000);
        auto beta=rat(b,100000);
        for(int e=0;e<300;e++){
            int h;check(bool(in>>h)&&h>=-200000000&&h<=200000000);
            Wide z=Wide(h)*U;I proj(div_lo(z,1000000000),-div_lo(-z,1000000000));
            lin[e]=(-2)*beta*proj;
        }
        curve::InputData<24> w;
        std::array<Range,300>box{};
        constexpr int limits[]={0,0,925,1200,1500,1750};
        for(int e=0;e<69;e++){
            int l,h;check(bool(in>>l>>h)&&580<=l&&l<h&&h<=1175);
            box[e]={l,h};
        }
        for(int j=69;j<300;j++) box[j]={limits[std::min(5,g.other[j-69].d)],2000};
#ifdef TEMPLATE_CHORDS
        // Additional measured pairs can be nonedges of the true map.
        int n;check(bool(in>>n)&&n>=0&&n<=69);
        for(int k=0;k<n;k++){
            int e,l,h;check(bool(in>>e>>l>>h)&&e>=69&&e<300&&925<=l&&l<h&&h<=2000);
            box[e]={l,h};
        }
#endif
        check(in.get()=='\n'&&bool(in.read(reinterpret_cast<char*>(&w),sizeof(w))));
        ctr=0;uint64_t before=proof.orig.visits;
        Z low=proof.bound(g,w,box.data(),U*eps/1000000);check(ctr==300);
        Z lower=guard(Wide(low)-(22*beta).b);
        std::cout<<key<<" "<<id<<" "<<b<<" "<<lower<<" "<<eps<<" "<<std::setprecision(10)
             << (243.8127603-lower/double(U))*100000/b<<" "<<proof.orig.visits-before<<std::endl;
    }
    check(in.eof());
}
}
int main(int argc,char**argv){
    cert::check(argc==2);std::ifstream in(argv[1],std::ios::binary);
    cert::check(in.is_open());cert::project(in);
}
