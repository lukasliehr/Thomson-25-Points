// Verify a single marked tree with the same leaf arithmetic as the map exclusions.
#define THOMSON_FLAT_PROOF
#include "../enclosure/parallel.cpp"
#include "../flips/settings.h"
int main(int argc,char **argv){
    check(argc==4);
    int jobs=std::stoi(argv[3]);
    check(jobs>=1&&jobs<=64);
    std::ifstream input(argv[1]);
    std::map<int,std::string>words;
    int id;std::string word;
    while(input>>id>>word)check(words.emplace(id,word).second);
    check(input.eof()&&!words.empty());
    std::ifstream data(argv[2],std::ios::binary);
    int n,m;
    check(bool(data>>n>>id>>m)&&n==1&&m>=1&&m<=4);
    Graph g;check(words.count(id)&&g.parse(words.at(id)));
    std::set<int> weak,all;
    for(int j=0;j<m;j++){
        int a,b;check(bool(data>>a>>b));
        int h=0;while(h<E&&(g.edge[h].i!=a||g.edge[h].j!=b))h++;
        check(h<E&&weak.insert(h).second);
    }
    check(assemble_flat(g,weak,all));
    std::array<Range,300> B{};
    constexpr int limits[]={0,0,925,1200,1500,1750};
    for(int e=69;e<300;e++)B[e]={limits[std::min(5,g.other[e-69].d)],2000};
    for(int e:all)B[e]={925,1175};
    bool coplanar[E]={};for(int e:weak)coplanar[e]=true;
    node(data,id,g,B,"");
    check(data.peek()==EOF&&!todo.empty());
    verify_leaves(jobs,coplanar);
    Z lower=cap;
    for(auto& t:todo)lower=std::min(lower,t->lower);
    check(Wide(lower)*10000000>Wide(2438127603LL)*cert::U);
    std::cout<<id<<" "<<lower<<" "<<todo.size()<<" "<<m;
    for(int e:weak)std::cout<<" "<<g.edge[e].i<<" "<<g.edge[e].j;
    std::cout<<std::endl;
}
