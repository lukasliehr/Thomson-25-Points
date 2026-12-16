#include "bounds.h"
#include <fstream>
#include <iomanip>
#include <iostream>
using namespace cert;
static Proof proof;
static int nleaf;
static int target;
static void check_node(std::istream &in, const Graph &g, Range box[300], int depth){
    check(depth<96);
    std::string kind;
    check(bool(in>>kind));
    if(kind=="L"){
        int eps;check(bool(in>>eps)&&eps>=1&&eps<=2000);
        Witness w;
        check(in.get()=='\n'&&bool(in.read(reinterpret_cast<char*>(&w),sizeof(w))));
        uint64_t visits=proof.visits, pairs=proof.univ;
        Z err=cert::U*eps/1000000;
        I lower=proof.bound(g,w,box,err,err/150);
        std::cout<<target<<" "<<nleaf++<<" "<<lower.a<<" "<<std::setprecision(12)
                 <<lower.a/double(cert::U)-243.8127603<<" "<<proof.visits-visits<<" "<<proof.univ-pairs<<std::endl;
        check(Wide(lower.a)*10000000>Wide(2438127603LL)*cert::U);
        return;
    }
    check(kind=="S");
    int key,b;check(bool(in>>key>>b)&&key>=0&&key<300&&box[key].lo<b&&b<box[key].hi);
    Range orig=box[key];
    box[key].hi=b;check_node(in,g,box,depth+1);
    box[key].lo=b;box[key].hi=orig.hi;check_node(in,g,box,depth+1);
    box[key]=orig;
}
int main(int argc,char **argv){
    check(argc==3);
    std::ifstream graphs(argv[1]);std::string word;int id;
    std::map<int,std::string> words;
    while(graphs>>id>>word)check(words.emplace(id,word).second);
    check(graphs.eof()&&!words.empty());
    std::ifstream in(argv[2],std::ios::binary);
    int n;check(bool(in>>n)&&n>0&&n<=int(words.size()));
    for(int i=0;i<n;i++){
        check(bool(in>>target)&&words.count(target));
        Graph g;check(g.parse(words.at(target)));words.erase(target);
        Range B[300];
        constexpr int limits[]={0,0,925,1200,1500,1750};
        for(int e=69;e<300;e++)B[e]={limits[std::min(5,g.other[e-69].d)],2000};
        check_node(in,g,B,0);
    }
    check(in.peek()==EOF);
    std::cout<<"certified "<<n<<" graphs with "<<nleaf<<" leaves in "<<clock()/double(CLOCKS_PER_SEC)<<" CPU seconds\n";
}
