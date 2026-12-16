/* Integer face scores for all eight status patterns in each triangle. */
#include "../cells/bounds.h"
#include <iostream>
#include <fstream>
using namespace cert;
static Proof proof;
int main(int argc,char **argv){
    check(argc==4);
    int target=std::stoi(argv[1]);
    std::ifstream input(argv[2]);
    int id; std::string word;
    while(input>>id>>word && id!=target){}
    Graph g;check(bool(input)&&id==target&&g.parse(word));
    Witness w;
    std::ifstream data(argv[3],std::ios::binary);
    int tolerance,rate;
    check(bool(data>>rate)&&rate==300);
    I reference[69];

    check(bool(data>>tolerance)&&tolerance>0&&tolerance<=1000);
    for(int e=0;e<69;e++){
        int i,j,h;
        check(bool(data>>i>>j>>h)&&i==g.edge[e].i&&j==g.edge[e].j&&h>0&&h<100000000);
        Wide z=Wide(h)*cert::U;
        reference[e]=I(div_lo(z,100000000),-div_lo(-z,100000000));
    }
    check(data.get()=='\n'&&bool(data.read(reinterpret_cast<char*>(&w),sizeof(w)))&&data.peek()==EOF);
    Z eps=cert::U*tolerance/1000000;
    I total;Poly p[300];I C[25];
    for(int j=0;j<25;j++){
        C[j]=fixed(w.lam[j]);total=total+twopi()*C[j];
        for(int l=0;l<LMAX;l++)for(int r=0;r<RANKMAX;r++)total=total-sq(fixed(w.y[l][j][r]))/2;
    }
    constexpr int limits[]={0,0,925,1200,1500,1750};
    for(int e=0;e<300;e++){
        auto [i,j,d]=e<69?g.edge[e]:g.other[e-69];
        for(int l=0;l<LMAX;l++){
            Wide t=0;for(int r=0;r<RANKMAX;r++)t+=Wide(w.y[l][i][r])*w.y[l][j][r];
            p[e].h[l]=I(div_lo(t,4),-div_lo(-t,4));
        }
        if(e<69){
            I beta=rat(rate,1000);
            p[e].h[0]=p[e].h[0]-2*beta*reference[e];
            p[e].h[1]=p[e].h[1]+beta*rat(2,3);
            total=total-beta*(rat(1,3)+sq(reference[e]));
        }
        if(e>=69)total=total-point(proof.nonedge(proof.pool({limits[std::min(d,5)],2000}),p[e],eps/150));
    }
    std::cout<<total.a<<std::endl;
    Dyad* pool[2]={&proof.pool({580,925}),&proof.pool({925,1175})};
    for(auto &f:g.face){
        Price m[3];const Poly *polys[3];Dyad *t[3];
        for(int i=0;i<3;i++){
            int e=f.e[i];polys[i]=p+e;
            std::cout<<e<<" ";
            for(int j=0;j<5;j++)m[i][j]=(j<3?1:f.sign[i])*fixed(w.edge[e][j]);
            check(m[i][0].a>=0&&m[i][1].a>=0&&m[i][2].a>=0);
            m[i][0]=m[i][0]+C[f.i[(i+1)%3]]+C[f.i[(i+2)%3]];
        }
        for(int z=0;z<8;z++){
            for(int i=0;i<3;i++)t[i]=pool[(z>>i)&1];
            std::cout<<proof.face(t,polys,m,eps,false)<<(z==7?"\n":" ");
        }
        std::cout.flush();
    }
}
