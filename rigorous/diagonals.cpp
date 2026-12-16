// Verify a lower bound for four sorted diagonal lengths.
#include "../consistency/proof.h"
#include "../flips/settings.h"
#include <iostream>

namespace {
using namespace cert;
static curve::Verifier solver;

// A single price table for all eight diagonals of four quadrilateral facets.
// Each variable is a shared chord in one triangulation and a nonedge in its complement.
constexpr int bins=50;
using Vector=std::array<I,bins>;
struct Table {
    I total;
    std::map<int,Vector> by_pair;
};
Table prices(const Graph& g, const curve::Input& w, const std::set<int>& weak,
            const std::set<int>& all, Z eps) {
    check(weak.size()==4 && all.size()==8);
    Table result; I &total=result.total; I C[25];
    std::map<int,Vector> score;
    Poly p[300];
    Range B[300];
    for(int j=0;j<25;j++){
        C[j]=curve::read(w.lambda[j]);
        total=total+twopi()*C[j];
        for(int l=0;l<13;l++)for(int r=0;r<16;r++)
            total=total-sq(curve::read(w.y[l][j][r]))/2;
    }
    for(int e=0;e<300;e++){
        auto [i,j,d]=e<69 ? g.edge[e] : g.other[e-69];
        for(int l=0;l<13;l++){
            Wide t=0;
            for(int r=0;r<16;r++)t+=Wide(w.y[l][i][r])*w.y[l][j][r];
            constexpr int denom=1<<(52-cert::B);
            p[e].h[l]=I(div_lo(t,denom),-div_lo(-t,denom));
        }
        constexpr int limits[]={0,0,925,1200,1500,1750};
        B[e]=all.count(e)?Range{925,1175}:e<69?Range{580,1175}:Range{limits[std::min(d,5)],2000};
        if(e>=69){
            if(!all.count(e))total=total-point(solver.orig.nonedge(solver.orig.pool(B[e]),p[e],eps/150));
            else for(int b=0;b<bins;b++){
                score[e][b]=point(solver.orig.nonedge(solver.orig.pool({925+5*b,930+5*b}),p[e],eps/150));
            }
        }
    }

    int count[69]={};
    for(auto &f:g.face){
        curve::Rates m[3];
        const Poly *poly[3];
        Dyad *t[3];
        int marked=-1;
        for(int i=0;i<3;i++){
            int e=f.e[i];
            poly[i]=p+e;
            t[i]=&solver.orig.pool(B[e]);
            check((e<69)&&(!all.count(e)||weak.count(e)));
            if(weak.count(e)){check(marked<0);marked=i;}
            m[i].setup(w.edge[e],C[f.i[(i+1)%3]]+C[f.i[(i+2)%3]],f.sign[i],weak.count(e));
        }
        if(marked<0){
            total=total-point(solver.face(t,poly,m,eps,true));
        }else{
            int e=f.e[marked];
            ++count[e];
            for(int high=0;high<bins;high++){
                t[marked]=&solver.orig.pool(Range{925+5*high,930+5*high});
                score[e][high]=score[e][high]+point(solver.face(t,poly,m,eps,false));
            }
        }
    }
    for(int e:all){
        if(e<69)check(weak.count(e)&&count[e]==2);
        auto [i,j,d]=e<69?g.edge[e]:g.other[e-69];
        check(i<j && result.by_pair.emplace(i*25+j,score.at(e)).second);
    }
    check(result.by_pair.size()==8);
    return result;
}
}
int main(int argc,char**argv){
    check(argc==2);
    std::ifstream in(argv[1],std::ios::binary);
    int n;
    check(bool(in>>n)&&n>0);
    for(int t=0;t<n;t++){
        int id,tol;
        std::string word;
        check(bool(in>>id>>tol>>word)&&tol>=1&&tol<=1000);
        Graph g;check(g.parse(word));
        std::set<int> weak,all;
        for(int i=0;i<4;i++){int e;check(bool(in>>e));check(weak.insert(e).second);}
        check(assemble_flat(g,weak,all));
        curve::Input w;
        check(in.get()=='\n'&&bool(in.read(reinterpret_cast<char*>(&w),sizeof(w))));
        Table table=prices(g,w,weak,all,cert::U*tol/1000000);
        std::cout<<id<<" "<<tol<<" "<<table.total.a;
        for(auto &[key,entries]:table.by_pair){
            std::cout<<" "<<key;
            for(auto &t:entries)std::cout<<" "<<t.b;
        }
        std::cout<<std::endl;
    }
    check(in.peek()==EOF);
}
