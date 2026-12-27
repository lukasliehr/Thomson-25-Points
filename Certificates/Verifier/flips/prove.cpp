#include "../consistency/proof.h"
#include "settings.h"
#include <iomanip>
using namespace cert;
static curve::Verifier solver;
static int leaves;
static Z node(std::istream &data,const Graph& g,Range ranges[300],const bool coplanar[69],int depth){
    check(depth<=40);
    std::string kind;
    check(bool(data>>kind));
    if(kind=="L"){
        int tol;check(bool(data>>tol)&&tol>0&&tol<=1000);
        curve::Input w;
        check(data.get()=='\n'&&bool(data.read(reinterpret_cast<char*>(&w),sizeof(w))));
        ++leaves;
        return solver.bound(g,w,ranges,cert::U*tol/1000000,coplanar);
    }
    int e,t;
    check(kind=="S"&&bool(data>>e>>t)&&e>=0&&e<300);
    Range saved=ranges[e];
    check(saved.lo<t&&t<saved.hi);
    ranges[e].hi=t;
    Z a=node(data,g,ranges,coplanar,depth+1);
    ranges[e]=saved;
    ranges[e].lo=t;
    Z b=node(data,g,ranges,coplanar,depth+1);
    ranges[e]=saved;
    return std::min(a,b);
}
int main(int argc,char**argv){
    check(argc==3);
    std::ifstream input(argv[1]);
    std::map<int,std::string>words;
    int id;std::string word;
    while(input>>id>>word)check(words.emplace(id,word).second);
    check(input.eof()&&!words.empty());
    std::ifstream data(argv[2],std::ios::binary);
    int n;check(bool(data>>n)&&n>0);
    for(int k=0;k<n;k++){
        int m;check(bool(data>>id>>m)&&m>=1&&m<=13);
        Graph g;check(words.count(id)&&g.parse(words.at(id)));
        std::set<int> weak,all;
        for(int j=0;j<m;j++){
            int a,b;check(bool(data>>a>>b));
            int h=0;while(h<E&&(g.edge[h].i!=a||g.edge[h].j!=b))h++;
            check(h<E&&weak.insert(h).second);
        }
        check(assemble_flat(g,weak,all));
        Range B[300];
        constexpr int limits[]={0,0,925,1200,1500,1750};
        for(int e=69;e<300;e++)B[e]={limits[std::min(5,g.other[e-69].d)],2000};
        for(int e:all)B[e]={925,1175};
        bool coplanar[E]={};for(int e:weak)coplanar[e]=true;
        leaves=0;
        Z lower=node(data,g,B,coplanar,0);
        std::cout<<id<<" "<<lower<<" "<<leaves<<" "<<m;
        for(int e:weak)std::cout<<" "<<g.edge[e].i<<" "<<g.edge[e].j;
        std::cout<<std::endl;
        check(Wide(lower)*10000000>Wide(2438127603LL)*cert::U);
    }
    check(data.peek()==EOF);
}
