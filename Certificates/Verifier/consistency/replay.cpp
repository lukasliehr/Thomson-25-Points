#include "proof.h"
#include <iomanip>
static curve::Verifier solver;
int main(int argc,char**argv){
    using namespace cert;
    check(argc==3);
    std::ifstream input(argv[1]);
    std::map<int,std::string>words;
    int id;std::string word;
    while(input>>id>>word)check(words.emplace(id,word).second);
    check(input.eof()&&!words.empty());
    std::ifstream data(argv[2],std::ios::binary);
    int n;check(bool(data>>n)&&n>0);
    for(int k=0;k<n;k++){
        int tol;check(bool(data>>id>>tol)&&tol>0&&tol<=1000);
        Graph g;check(words.count(id)&&g.parse(words.at(id)));words.erase(id);
        curve::Input w;
        check(data.get()=='\n'&&bool(data.read(reinterpret_cast<char*>(&w),sizeof(w))));
        Range B[300];
        constexpr int limits[]={0,0,925,1200,1500,1750};
        for(int e=69;e<300;e++)B[e]={limits[std::min(5,g.other[e-69].d)],2000};
        auto start=clock();auto count=solver.orig.visits;
        Z lower=solver.bound(g,w,B,cert::U*tol/1000000);
        std::cout<<id<<" "<<lower<<" "<<std::setprecision(9)<<lower/double(cert::U)-243.8127603<<" "<<solver.orig.visits-count<<" "<<(clock()-start)/double(CLOCKS_PER_SEC)<<std::endl;
#ifndef DISCOVERY
        check(Wide(lower)*10000000>Wide(2438127603LL)*cert::U);
#endif
    }
    check(data.peek()==EOF);
}
