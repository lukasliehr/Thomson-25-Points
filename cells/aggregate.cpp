#include "bounds.h"
#include <fstream>
#include <iostream>
using namespace cert;
static Proof proof;
int main(int argc,char**argv){
    check(argc==3);
    std::ifstream words(argv[1]);
    int id; std::string word;
    while(words>>id>>word && id!=430){}
    Graph g;
    check(bool(words)&&id==430&&g.parse(word));
    std::ifstream in(argv[2],std::ios::binary);
    int numerator,eps;
    check(bool(in>>numerator>>eps)&&numerator>0&&numerator<1000&&eps>0&&eps<1000);
    I target[69];
    for(int e=0;e<69;e++){
        int i,j,h;
        check(bool(in>>i>>j>>h)&&i==g.edge[e].i&&j==g.edge[e].j&&h>0&&h<100000000);
        Wide z=Wide(h)*cert::U;
        target[e]=I(div_lo(z,100000000),-div_lo(-z,100000000));
    }
    Witness w;
    check(in.get()=='\n'&&bool(in.read(reinterpret_cast<char*>(&w),sizeof(w)))&&in.peek()==EOF);
    Range B[300];
    constexpr int limits[]={0,0,925,1200,1500,1750};
    for(int e=69;e<300;e++)B[e]={limits[std::min(5,g.other[e-69].d)],2000};
    Z err=cert::U*eps/1000000;
    I lower=proof.bound(g,w,B,err,err/150,target,rat(numerator,1000));
    std::cout<<numerator<<" "<<lower.a<<" "<<(243.8127603-lower.a/double(cert::U))*1000/numerator<<std::endl;
    check(Wide(lower.a)*10000000>Wide(2438127603LL-numerator*5180)*cert::U);
}
