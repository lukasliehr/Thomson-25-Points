#include "../consistency/proof.h"
#include <iomanip>
#include <set>
using namespace cert;
static curve::Verifier solver;
static int id, leaves=0;
static int64_t threshold;
static bool valid=true;
static void node(std::istream &in,const Graph& g, Range b[300],std::string prefix) {
    check(prefix.size()<=40);
    std::string kind;
    check(bool(in>>kind));
    if(kind=="L"){
        int tol;check(bool(in>>tol) && tol>=1 && tol<=1000);
        curve::Input w;
        check(in.get()=='\n' && bool(in.read((char*)&w,sizeof w)));
        auto t=std::clock();
        auto n=solver.orig.visits;
        Z bound=solver.bound(g,w,b,cert::U*tol/1000000);
        std::cout<<id<<"_"<<prefix<<" "<<tol<<" "<<bound<<" "<<std::setprecision(10)<<bound/double(cert::U)-243.8127603<<" "<<solver.orig.visits-n<<" "<<(std::clock()-t)/double(CLOCKS_PER_SEC)<<std::endl;
        leaves++;
        if(Wide(bound)*10000000<=Wide(threshold)*cert::U)valid=false;
        return;
    }
    int e,cut;
    check(kind=="S" && bool(in>>e>>cut));
    check(e>=0&&e<69&&b[e].lo<cut&&cut<b[e].hi);
    Range saved=b[e];
    b[e].hi=cut;
    node(in,g,b,prefix+"0");
    b[e]=saved;
    b[e].lo=cut;
    node(in,g,b,prefix+"1");
    b[e]=saved;
}
int main(int argc,char**argv){
    check(argc==4);
    threshold=std::stoll(argv[3]);check(threshold>0&&threshold<=2438127603LL);
    std::ifstream input(argv[1]);
    std::map<int,std::string>words;
    std::string word;
    while(input>>id>>word)check(words.emplace(id,word).second);
    check(input.eof()&&!words.empty());
    std::ifstream data(argv[2],std::ios::binary);
    int n;check(bool(data>>n)&&n>0);
    for(int k=0;k<n;k++){
        Graph g;check(bool(data>>id) && words.count(id) && g.parse(words.at(id)));
        words.erase(id);
        Range b[300];
        constexpr int limits[]={0,0,925,1200,1500,1750};
        for(int e=69;e<300;e++)b[e]={limits[std::min(5,g.other[e-69].d)],2000};
        node(data,g,b,"");
    }
    check(data.peek()==EOF&&valid&&words.empty());
    std::cout<<"trees "<<n<<" leaves "<<leaves<<std::endl;
}
