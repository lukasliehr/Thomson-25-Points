#include "../cells/enclose.h"
#include <iostream>
#include <fstream>
#include <array>
#include <string>
#include <thread>
#include <atomic>

// Add the 69 squared-error prices to the ordinary interval evaluator.
// The existing verifier constructs its array of exactly 300 evaluators
// in the order of the pairs at the start of each call to bound().
namespace cert {
static I target[69];
static thread_local I penalty;
static thread_local unsigned counter;
struct Penalized : Poly {
    const unsigned e = counter++;
    std::pair<I,I> eval(const Basis& x, const Segment& s) const {
        if(e >= 69) return Poly::eval(x,s);
        Poly p = *this;
        p.h[0] = p.h[0] - 2*penalty*target[e];
        p.h[1] = p.h[1] + 2*penalty/3;
        auto y = p.eval(x,s);
        y.first = y.first + penalty*(rat(1,3)+sq(target[e]));
        return y;
    }
};
}
#define Poly Penalized
#include "../consistency/proof.h"
#undef Poly

namespace cert {
struct Cell {
    std::string path;
    int b,eps;
    std::array<Range,300> box;
    curve::Input witness;
    Z lower;
    uint64_t visits;
};
static Graph g;
static std::vector<std::unique_ptr<Cell>> cells;
static void node(std::istream &in,std::array<Range,300>&box,const std::string& path){
    check(path.size()<50);
    std::string kind;
    check(bool(in>>kind));
    if(kind=="S"){
        int e,t;
        check(bool(in>>e>>t)&&e>=0&&e<300&&box[e].lo<t&&t<box[e].hi);
        Range old=box[e];
        box[e].hi=t;node(in,box,path+"0");
        box[e]=old;box[e].lo=t;node(in,box,path+"1");
        box[e]=old;
        return;
    }
    auto c=std::make_unique<Cell>();
    check(kind=="L"&&bool(in>>c->b>>c->eps)&&c->b>0&&c->b<=2000&&c->eps>0&&c->eps<=2000);
    check(in.get()=='\n'&&bool(in.read(reinterpret_cast<char*>(&c->witness),sizeof(c->witness))));
    c->box=box;c->path=path;
    cells.push_back(std::move(c));
}
static std::atomic<size_t> first;
static void replay(){
    curve::Verifier proof;
    for(;;){
        auto i=first.fetch_add(1);
        if(i>=cells.size())return;
        auto &c=*cells[i];
        penalty=rat(c.b,1000);counter=0;
        uint64_t before=proof.orig.visits;
        c.lower=proof.bound(g,c.witness,c.box.data(),U*c.eps/1000000);
        check(counter==300);
        c.visits=proof.orig.visits-before;
        // E - b/1000 * sum((t_e - rounded_target_e)^2)
        // exceeds 243.8127603 - b/1000 * .399998
        check(Wide(c.lower)*1000000000>Wide(243812760300LL-399998LL*c.b)*U);
    }
}
void verify(std::istream &in,const std::string &word,int jobs){
    check(g.parse(word)&&jobs>=1&&jobs<=32);
    for(int e=0;e<69;e++){
        int i,j,h;
        check(bool(in>>i>>j>>h)&&i==g.edge[e].i&&j==g.edge[e].j&&0<h&&h<100000000);
        Wide z=Wide(h)*U;
        target[e]=I(div_lo(z,100000000),-div_lo(-z,100000000));
    }
    std::array<Range,300>box{};
    constexpr int limits[]={0,0,925,1200,1500,1750};
    for(int j=69;j<300;j++) box[j]={limits[std::min(5,g.other[j-69].d)],2000};
    node(in,box,"z");
    check(in.peek()==EOF&&!cells.empty());
    std::vector<std::thread> pool;
    for(int k=0;k<jobs;k++)pool.emplace_back(replay);
    for(auto &t:pool)t.join();
    for(auto &c:cells)
        std::cout<<c->path<<" "<<c->b<<" "<<c->lower<<" "<<c->eps<<" "<<c->visits<<"\n";
}
}
int main(int argc,char**argv){
    cert::check(argc==4);
    std::ifstream in(argv[2],std::ios::binary);
    cert::verify(in,argv[1],std::stoi(argv[3]));
}
