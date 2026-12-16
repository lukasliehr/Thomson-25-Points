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
void project(std::istream &in, bool restricted){
    I Q[25][25];
    for(int i=0;i<25;i++)for(int j=0;j<25;j++){
        int h;check(bool(in>>h)&&h>=-200000000&&h<=200000000);
        Wide z=Wide(h)*U;
        Q[i][j]=I(i==j)-I(div_lo(z,1000000000)-2300,-div_lo(-z,1000000000)+2300);
    }
    int id,eps,b;
    unsigned mask;
    std::string word,perm;
    while(in>>id>>word>>perm>>mask>>b>>eps){
        Graph g;check(g.parse(word)&&b>0&&b<=2000&&eps>0&&eps<=2000&&mask>0&&mask<(1u<<25));
        auto p=perm;sort(p.begin(),p.end());check(p=="abcdefghijklmnopqrstuvwxy");
        auto beta=rat(b,1000),rho=rat(1,25);
        auto constant=22*rho;
        for(int k=0;k<25;k++)if((mask>>k)&1u)
            constant=constant+Q[perm[k]-97][perm[k]-97];
        for(int e=0;e<300;e++){
            auto [i,j,d]=e<69?g.edge[e]:g.other[e-69];
            int a=perm[i]-97,c=perm[j]-97;
            auto w=rho*Q[a][c];
            for(int k=0;k<25;k++)if((mask>>k)&1u)
                w=w+Q[perm[k]-97][a]*Q[perm[k]-97][c];
            lin[e]=2*beta*w;
        }
        std::array<Range,300>box{};
        if(restricted){
            for(int j=0;j<69;j++){
                check(bool(in>>box[j].lo>>box[j].hi));
                check(580<=box[j].lo&&box[j].lo<box[j].hi&&box[j].hi<=1175);
            }
        }
        curve::Input w;
        check(in.get()=='\n'&&bool(in.read(reinterpret_cast<char*>(&w),sizeof(w))));
        constexpr int limits[]={0,0,925,1200,1500,1750};
        for(int j=69;j<300;j++) box[j]={limits[std::min(5,g.other[j-69].d)],2000};
        ctr=0;uint64_t before=proof.orig.visits;
        Z low=proof.bound(g,w,box.data(),U*eps/1000000);
        Z lower=guard(Wide(low)-(constant*beta).b);check(ctr==300);
        std::cout<<id<<" "<<mask<<" "<<b<<" "<<lower<<" "<<eps<<" "<<std::setprecision(10)
             << (243.8127603-lower/double(U))*1000/b<<" "<<proof.orig.visits-before<<std::endl;
    }
    check(in.eof());
}
}
int main(int argc,char**argv){
    cert::check(argc==2||(argc==3&&std::string(argv[2])=="--restricted"));std::ifstream in(argv[1],std::ios::binary);
    cert::project(in,argc==3);
}
