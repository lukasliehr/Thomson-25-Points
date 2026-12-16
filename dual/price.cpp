#include "../consistency/proof.h"
#include <iomanip>
#include <string>
using namespace cert;

static curve::Verifier solver;
constexpr int vertex=2, n=6, bins=4, levels=5;
constexpr int cut[]={580,755,850,955,1175};
constexpr int slope[]={-60,-20,0,20,60}; // in units 1/10000
constexpr int ring[]={0,1,8,9,10,3};
static Z top[n][bins][bins][levels];

int main(){
    std::ifstream graphs("../enclosure/left.txt");
    int id;std::string word;
    while(graphs>>id>>word && id!=60){}
    Graph g;check(bool(graphs)&&id==60&&g.parse(word));
    curve::Input w;
    int32_t examples[n][3];
    std::ifstream source("price.bin",std::ios::binary);
    check(bool(source.read((char*)&w,sizeof w)));
    check(bool(source.read((char*)examples,sizeof examples)));
    check(source.peek()==EOF);
    int idx[25][25];for(auto& row:idx)std::fill_n(row,25,-1);
    Poly p[69];
    for(int e=0;e<69;e++){
        auto [i,j,d]=g.edge[e];
        idx[i][j]=idx[j][i]=e;
        for(int l=0;l<13;l++){
            Wide q=0;
            for(int r=0;r<16;r++){
                auto a=w.y[l][i][r],b=w.y[l][j][r];
                curve::read(a);curve::read(b);q+=Wide(a)*b;
            }
            constexpr int den=1<<(2*curve::scale-cert::B);
            p[e].h[l]=I(div_lo(q,den),-div_lo(-q,den));
        }
    }
    check(g.degree[vertex]==n);
    bool seen[25]={};
    I independent;
    for(int j=0;j<n;j++){
        int i=vertex,a=ring[j],b=ring[(j+1)%n];
        check(!seen[a]);seen[a]=true;
        bool found=false;
        for(auto& f:g.face)for(int k=0;k<3;k++){
            if(f.i[k]==i&&f.i[(k+1)%3]==a&&f.i[(k+2)%3]==b)found=true;
        }
        check(found);
        int edge[]={idx[a][b],idx[b][i],idx[i][a]};
        int u[]={a,b,i},v[]={b,i,a};
        const Poly *poly[3];I d[3];
        for(int k=0;k<3;k++){
            check(edge[k]>=0);poly[k]=p+edge[k];
            int t=examples[j][k];check(t>=5838&&t<=11750);d[k]=rat(t,10000);
        }
        I A=sq(d[0]),B=sq(d[1]),C=sq(d[2]);
        check(((4*B*C-sq(B+C-A))*sq(rat(607,1000))-A*B*C).a>0);
        for(int h=0;h<levels;h++){
            curve::Rates m[3];
            I lambda=rat(slope[h],10000);
            for(int k=0;k<3;k++){
                I w0=curve::read(w.lambda[u[k]])+curve::read(w.lambda[v[k]]);
                if(k)w0=w0+lambda;
                m[k].setup(w.edge[edge[k]],w0,u[k]>v[k]?1:-1);
                if(slope[h]!=0)continue;
                int t=examples[j][k];
                Segment s(rat(t-1,10000),rat(t+1,10000));Basis basis{};basis.make(s);
                Side side(s,poly[k]->eval(basis,s),m[k].base);m[k].adjust(side);
                I x=d[k],y=d[(k+1)%3],z=d[(k+2)%3];
                I angle=asin_center((sq(y)+sq(z)-sq(x))/(y*z*(4-sq(x)).sqrt()));
                independent=independent+side.q+side.mu*angle;
            }
            for(int t=0;t<bins;t++)for(int l=0;l<bins;l++){
                Dyad *domain[3]={&solver.orig.pool({580,1175}),
                      &solver.orig.pool({cut[l],cut[l+1]}),&solver.orig.pool({cut[t],cut[t+1]})};
                top[j][t][l][h]=solver.face(domain,poly,m,cert::U*160/1000000,false);
            }
        }
        std::cerr<<"face "<<j<<" visits "<<solver.orig.visits<<std::endl;
    }
    Z upper=-1000*cert::U;
    for(int code=0;code<(1<<(2*n));code++){
        Z best=1000*cert::U;
        for(int h=0;h<levels;h++){
            I score=-twopi()*rat(slope[h],10000);
            for(int j=0;j<n;j++){
                int t=(code>>(2*j))&3,l=(code>>(2*((j+1)%n)))&3;
                score=score+point(top[j][t][l][h]);
            }
            best=std::min(best,score.b);
        }
        upper=std::max(upper,best);
    }
    std::cout<<independent.a<<" "<<upper<<" "<<independent.a-upper<<" "<<std::setprecision(12)
             <<(independent.a-upper)/double(cert::U)<<std::endl;
    check(independent.a>upper);
}
