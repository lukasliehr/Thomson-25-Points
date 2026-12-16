// Verify a lower bound for four sorted diagonal lengths.
#include "../consistency/proof.h"
#include "../flips/settings.h"
#include <iostream>

namespace {
using namespace cert;
static curve::Verifier solver;

// The arrays are indexed as in the earlier matrix verifier. Each designated
// diagonal has two private faces. Compute a common five-bin price table for
// those two faces and check all four order-statistic restrictions below.
using Result=std::array<Z,4>;
constexpr int bp[]={925,1060,1070,1080,1110,1175};
Result threshold(const Graph& g, const curve::Input& w, const std::set<int>& weak,
            const std::set<int>& all, Z eps) {
    check(weak.size()==4 && all.size()==8);
    I total, C[25];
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
        if(e>=69) total=total-point(solver.orig.nonedge(solver.orig.pool(B[e]),p[e],eps/150));
    }
    I score[69][5];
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
            for(int high=0;high<5;high++){
                t[marked]=&solver.orig.pool(Range{bp[high],bp[high+1]});
                score[e][high]=score[e][high]+point(solver.face(t,poly,m,eps,false));
            }
        }
    }
    // Each face meets at most one designated edge. For each of the
    // 5^4 choices, sum its two face bounds at the SAME interval.
    Result answer;
    answer.fill(cap);
    for(int which=0;which<625;which++){
        int n=which,index=0;
        std::array<int,4> levels;
        I upper;
        for(int e:weak){
            check(count[e]==2);
            int k=n%5; n/=5;
            levels[index++]=k;
            upper=upper+score[e][k];
        }
        std::sort(levels.begin(),levels.end());
        Z value=(total-upper).a;
        for(int k=0;k<4;k++)if(levels[k]>=1+k)
            answer[k]=std::min(answer[k],value);
    }
    return answer;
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
        Result low=threshold(g,w,weak,all,cert::U*tol/1000000);
        std::cout<<id<<" "<<tol;for(auto v:low)std::cout<<" "<<v;std::cout<<std::endl;
    }
    check(in.peek()==EOF);
}
