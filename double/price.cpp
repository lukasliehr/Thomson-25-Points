// Verify a short pair of chords with controlled inverse powers on the cross chords.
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
        if(e<69) return r*sq(r);
        I v=sq(r.inv());
        return rat(315,1000)*(4*sq(v)-v/2-rat(1,8));
    }
    std::pair<I,I> eval(const Basis& x,const Segment& s) const {
        auto [v,d]=Poly::eval(x,s);
        if(charge[e].b==0)return {v,d};
        auto cap=e<69 ? rat(77,100) : rat(58,100);
        I midpoint=penalty(s.m);
        I value(std::min(cap.a,midpoint.a),std::min(cap.b,midpoint.b));
        I q=penalty(s.d);
        I slope;
        if(q.a<cap.b){
            if(e<69)slope=3*sq(s.d);
            else{
                I r=s.d.inv(),u=sq(r);
                slope=rat(315,1000)*r*u*(1-16*u);
            }
            if(q.b>=cap.a)slope=I(std::min(Z(0),slope.a),std::max(Z(0),slope.b));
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
            int a,p,q,c;check(bool(in>>a>>p>>q>>c));
            std::array<int,4> row={a,p,q,c};std::sort(row.begin(),row.end());
            check(row[0]>=0&&row[3]<25&&std::adjacent_find(row.begin(),row.end())==row.end());
            check(edge[a][p]<69&&edge[q][c]<69&&edge[a][q]>=69&&edge[p][c]>=69);
            for(int e:{edge[a][p],edge[q][c],edge[a][q],edge[p][c]})
                charge[e]=charge[e]+beta/n;
        }
        curve::Input w;
        check(in.get()=='\n'&&bool(in.read(reinterpret_cast<char*>(&w),sizeof(w))));
        std::array<Range,300>box{};
        constexpr int limits[]={0,0,925,1200,1500,1750};
        for(int j=69;j<300;j++) box[j]={limits[std::min(5,g.other[j-69].d)],2000};
        ctr=0;uint64_t before=proof.orig.visits;
        Z low=proof.bound(g,w,box.data(),U*eps/1000000);check(ctr==300);
        Z lower=guard(Wide(low)+(beta*rat(90,100)).a);
        std::cout<<id<<" "<<n<<" "<<b<<" "<<lower<<" "<<eps<<" "<<std::setprecision(10)
             << (243.8127603-low/double(U))*500/b<<" "<<proof.orig.visits-before<<std::endl;
    }
    check(in.eof());
}
}
int main(int argc,char**argv){
    cert::check(argc==2);std::ifstream in(argv[1],std::ios::binary);
    cert::check(in.is_open());cert::run(in);
}
