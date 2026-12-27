// Verify a contraction certificate for simultaneous recovery of four charges.
#include "../cells/enclose.h"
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
        I t=r.inv(),u=sq(t);
        if(e<69) return sq(pos(1-10*t*u/31));
        return sq(rat(2178,3100)*sq(u));
    }
    std::pair<I,I> eval(const Basis& x,const Segment& s) const {
        auto [v,d]=Poly::eval(x,s);
        if(charge[e].b==0)return {v,d};
        I z=penalty(s.m);
        I value(std::min(U,z.a),std::min(U,z.b));
        I q=penalty(s.d);
        I slope;
        if(q.a<U){
            I t=s.d.inv();
            if(e<69){
                I w=10*t*sq(t)/31;
                slope=6*t*w*pos(1-w);
            } else slope=-8*t*q;
            if(q.b>=U)slope=I(std::min(Z(0),slope.a),std::max(Z(0),slope.b));
        }
        return {v+charge[e]*value,d+s.h*charge[e]*slope};
    }
};
}
#define Poly Marked
#include "../consistency/proof.h"
#undef Poly
namespace cert{
static curve::Verifier proof;
void run(std::istream &in){
    int id,eps,b,n;
    std::string word;
    while(in>>id>>word>>n>>b>>eps){
        Graph g;check(g.parse(word)&&b>0&&b<=2000&&eps>0&&eps<=2000&&n>=1&&n<=250);
        auto beta=rat(b,1000);
        int edge[25][25];
        for(int e=0;e<300;e++){
            auto [i,j,d]=e<69?g.edge[e]:g.other[e-69];
            edge[i][j]=edge[j][i]=e;
            charge[e]=I(0);
        }
        for(int s=0;s<n;s++){
            std::array<int,8> row;
            int a[4],p[4];
            for(int j=0;j<4;j++){
                check(bool(in>>a[j]>>p[j]));
                row[2*j]=a[j];row[2*j+1]=p[j];
            }
            std::sort(row.begin(),row.end());
            check(row[0]>=0&&row[7]<25&&std::adjacent_find(row.begin(),row.end())==row.end());
            for(int j=0;j<4;j++)for(int k=0;k<4;k++){
                int e=edge[a[j]][p[k]];
                check((e<69)==(j==k));
                charge[e]=charge[e]+beta/n;
            }
        }
        curve::Input w;
        check(in.get()=='\n'&&bool(in.read(reinterpret_cast<char*>(&w),sizeof(w))));
        std::array<Range,300>box{};
        constexpr int limits[]={0,0,925,1200,1500,1750};
        for(int j=69;j<300;j++) box[j]={limits[std::min(5,g.other[j-69].d)],2000};
        ctr=0;uint64_t before=proof.orig.visits;
        Z low=proof.bound(g,w,box.data(),U*eps/1000000);check(ctr==300);
        Z lower=guard(Wide(low)+(beta*rat(85,100)).a);
        std::cout<<id<<" "<<n<<" "<<b<<" "<<lower<<" "<<eps<<" "<<std::setprecision(10)
             << (243.8127603-low/double(U))*1000/b<<" "<<proof.orig.visits-before<<std::endl;
    }
    check(in.eof());
}
}
int main(int argc,char**argv){
    cert::check(argc==2);std::ifstream in(argv[1],std::ios::binary);
    cert::check(in.is_open());cert::run(in);
}
