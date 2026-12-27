// Price a nonnegative combination of two-receiver matching scores.
#include "../../cells/enclose.h"
#include <iostream>
#include <fstream>
#include <iomanip>
#include <array>
namespace cert {
static I charge[300];
static unsigned ctr;
struct Marked: Poly {
    const unsigned e=ctr++;
    I penalty(I r) const {
        I q=20*sq(sq(r.inv()))/87;
        if(e<69) return sq(pos(1-q));
        return sq(rat(1925,1000)*q);
    }
    std::pair<I,I> eval(const Basis& x,const Segment& s) const {
        auto [v,d]=Poly::eval(x,s);
        if(charge[e].b==0)return {v,d};
        I z=penalty(s.m), slope;
        I t=s.d.inv();
        if(e<69){
            I w=20*sq(sq(t))/87;
            slope=8*t*w*pos(1-w);
        } else slope=-8*t*penalty(s.d);
        return {v+charge[e]*z,d+s.h*charge[e]*slope};
    }
};
}
#define Poly Marked
#include "../../consistency/proof.h"
#undef Poly
namespace cert{
static curve::Verifier proof;
void run(std::istream &in){
    int id,eps,n;
    std::string word;
    while(in>>id>>word>>n>>eps){
        Graph g;check(g.parse(word)&&eps>0&&eps<=2000&&n>=1&&n<=512);
        int edge[25][25];
        for(int e=0;e<300;e++){
            auto [i,j,d]=e<69?g.edge[e]:g.other[e-69];
            edge[i][j]=edge[j][i]=e;
            charge[e]=I(0);
        }
        Z total=0;
        for(int s=0;s<n;s++){
            Z amount;
            check(bool(in>>amount)&&amount>0&&amount<=U);
            total+=amount;
            check(total<=U);
            std::array<int,15> labels;
            int a[5],b[5],p[5];
            for(int j=0;j<5;j++){
                check(bool(in>>a[j]>>b[j]>>p[j]));
                labels[3*j]=a[j];labels[3*j+1]=b[j];labels[3*j+2]=p[j];
            }
            std::sort(labels.begin(),labels.end());
            check(labels[0]>=0&&labels[14]<25&&std::adjacent_find(labels.begin(),labels.end())==labels.end());
            for(int j=0;j<5;j++){
                bool triangle=false;
                for(auto& face:g.face){
                    auto has=[&](int i){return i==face.i[0]||i==face.i[1]||i==face.i[2];};
                    if(has(a[j])&&has(b[j])&&has(p[j]))triangle=true;
                }
                check(triangle);
                for(int k=0;k<5;k++)for(int u:{a[j],b[j]}){
                    int e=edge[u][p[k]];
                    check((e<69)==(j==k));
                    charge[e]=charge[e]+point(amount)*(j==k?rat(5,8):rat(10,21));
                }
            }
        }
        curve::InputData<24> w;
        std::array<Range,300>box{};
        constexpr int limits[]={0,0,925,1200,1500,1750};
        for(int j=69;j<300;j++) box[j]={limits[std::min(5,g.other[j-69].d)],2000};
        check(in.get()=='\n'&&bool(in.read(reinterpret_cast<char*>(&w),sizeof(w))));
        ctr=0;uint64_t before=proof.orig.visits;
        Z low=proof.bound(g,w,box.data(),U*eps/1000000);check(ctr==300);
        Z lower=guard(Wide(low)+total);
        std::cout<<id<<" "<<n<<" "<<total<<" "<<lower<<" "<<eps<<" "<<std::setprecision(10)
             << 1+(243.8127603-lower/double(U))*U/total<<" "<<proof.orig.visits-before<<std::endl;
    }
    check(in.eof());
}
}
int main(int argc,char**argv){
    cert::check(argc==2);std::ifstream in(argv[1],std::ios::binary);
    cert::check(in.is_open());cert::run(in);
}
