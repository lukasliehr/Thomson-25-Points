#include "../consistency/proof.h"
#include <thread>
#include <atomic>
#include <iomanip>
#include <sstream>
using namespace cert;
struct Task{
    int id,eps;
    Graph *g;
    std::string prefix;
    std::array<Range,300> B;
    curve::Input w;
    Z lower=0;
};
static std::vector<std::unique_ptr<Task>> todo;
static void node(std::istream &in,int id,Graph &g,std::array<Range,300>&b,std::string key){
    check(key.size()<=80);
    std::string code;check(bool(in>>code));
    if(code=="L"){
        auto t=std::make_unique<Task>();
        t->g=&g;t->id=id;t->B=b;t->prefix=key;
        check(bool(in>>t->eps)&&t->eps>=1&&t->eps<=1000);
        check(in.get()=='\n'&&bool(in.read(reinterpret_cast<char*>(&t->w),sizeof(t->w))));
        todo.push_back(std::move(t));return;
    }
    int e,cut;check(code=="S"&&bool(in>>e>>cut)&&e>=0&&e<300);
    Range saved=b[e];check(saved.lo<cut&&cut<saved.hi);
    b[e].hi=cut;
    node(in,id,g,b,key+"0");
    b[e]=saved;b[e].lo=cut;
    node(in,id,g,b,key+"1");
    b[e]=saved;
}
static void verify_leaves(int jobs, const bool* coplanar=nullptr){
    std::atomic<size_t> first=0;
    auto run=[&](){
        curve::Verifier solver;
        for(;;){
            size_t i=first.fetch_add(1);if(i>=todo.size())return;
            auto& t=*todo[i];
            t.lower=solver.bound(*t.g,t.w,t.B.data(),cert::U*t.eps/1000000,coplanar);
        }
    };
    std::vector<std::thread> pool;
    for(int i=0;i<jobs&&size_t(i)<todo.size();++i)pool.emplace_back(run);
    for(auto &p:pool)p.join();
}
#ifndef THOMSON_FLAT_PROOF
int main(int argc,char**argv){
    check(argc==5);
    int jobs=std::stoi(argv[4]);int64_t threshold=std::stoll(argv[3]);
    check(jobs>0&&jobs<=128&&threshold>0&&threshold<=2438127603LL);
    std::ifstream input(argv[1]);int id;std::string word;
    std::map<int,std::string>words;
    while(input>>id>>word)check(words.emplace(id,word).second);
    check(input.eof()&&!words.empty());
    std::ifstream data(argv[2],std::ios::binary);
    int n;check(bool(data>>n)&&n>0&&std::size_t(n)==words.size());
    std::vector<Graph> graphs(n);
    for(auto &g:graphs){
        check(bool(data>>id)&&words.count(id)&&g.parse(words.at(id)));
        words.erase(id);
        std::array<Range,300> b{};
        constexpr int limits[]={0,0,925,1200,1500,1750};
        for(int e=69;e<300;e++)b[e]={limits[std::min(5,g.other[e-69].d)],2000};
        node(data,id,g,b,"");
    }
    check(data.peek()==EOF&&words.empty()&&!todo.empty());
    verify_leaves(jobs);
    bool valid=true;
    for(auto &item:todo){
        auto &t=*item;
        std::cout<<t.id<<"_"<<t.prefix<<" "<<t.eps<<" "<<t.lower<<" "<<std::setprecision(12)<<t.lower/double(cert::U)-243.8127603<<'\n';
        if(Wide(t.lower)*10000000<=Wide(threshold)*cert::U)valid=false;
    }
    std::cout.flush();
    check(valid);
    std::cout<<"trees "<<n<<" leaves "<<todo.size()<<std::endl;
}
#endif
