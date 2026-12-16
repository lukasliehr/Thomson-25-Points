/* Each witness applies to one specified closed slab of row 430.
   This program never claims to exclude the entire graph. */
#include "bounds.h"
#include <fstream>
#include <iomanip>
#include <iostream>
using namespace cert;
int main(int argc,char **argv){
    check(argc==3);
    std::ifstream graphs(argv[1]);std::string word;int id;
    while(graphs>>id>>word&&id!=430){}
    Graph g;check(bool(graphs)&&id==430&&g.parse(word));
    Proof proof;
    std::ifstream in(argv[2],std::ios::binary);
    int n;check(bool(in>>n)&&n>0);
    for(int j=0;j<n;j++){
        Range B[300];constexpr int limits[]={0,0,925,1200,1500,1750};
        for(int e=69;e<300;e++)B[e]={limits[std::min(5,g.other[e-69].d)],2000};
        int r,s,t,e,eps;
        check(bool(in>>e>>s>>t>>eps));
        check(0<=e&&e<69&&580<=s&&s<t&&t<=1175&&eps>0&&eps<=2000);
        B[e]=Range{s,t};
        Witness w;
        check(in.get()=='\n'&&bool(in.read(reinterpret_cast<char*>(&w),sizeof(w))));
        Z err=cert::U*eps/1000000;I lower=proof.bound(g,w,B,err,err/150);
        std::cout<<430<<" "<<g.edge[e].i<<" "<<g.edge[e].j<<" "<<s<<" "<<t<<" "<<lower.a<<" "
                 <<std::setprecision(12)<<lower.a/double(cert::U)-243.8127603<<std::endl;
        check(Wide(lower.a)*10000000>Wide(2438127603LL)*cert::U);
    }
    check(in.peek()==EOF);
}
