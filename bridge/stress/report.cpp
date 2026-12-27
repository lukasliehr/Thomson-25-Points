#include "model.h"
#include <iomanip>
int main(int argc,char** argv){
    string root=argv[1],out=argv[2],init=argv[3],word;
    auto Q=make_unique<Fine>();
    ifstream input(root+".domain");
    input>>word;
    Interval box[E];
    for(auto& q: box){ int a,b; input>>a>>b; q={a*.001,b*.001}; }
    if(!Q->build(word,root+".ref"))abort();
    Q->region(box);
    Params p;
    if(!ifstream(init,ios::binary).read((char*)&p,sizeof p))abort();
    Q->load(p);
    int rounds=setting("ROUNDS",8), steps=setting("STEPS",150);
    double sig=setting("SIG",3e-6);
    auto st=clock();
    for(int k=0;k<rounds;k++){
        double score=Q->rescore(24,true);
        Q->prox=setting("PROX",.02)*pow(.7,k);
        Q->fit(sig,steps);
    }
    ofstream s(out); s<<setprecision(16);
    for(int r=0;r<20;r++){
        Q->fit(sig,10);
        Q->unpack(Q->x);
        Q->sides();
        for(int f=0;f<F;f++){
            const auto& a=Q->G.face[f];
            const auto& Z=Q->sel[f];
            double u[Fine::CAP];
            Q->values(f,u);Q->softmax(u,Z.n,sig);
            for(int j=0;j<Z.n;j++) if(u[j]>1e-14)
                s<<a.i[0]<<" "<<a.i[1]<<" "<<a.i[2]<<" "<<Q->H0+Q->DH*(Z.k[0][j]+Z.w[0][j])<<" "<<Q->H0+Q->DH*(Z.k[1][j]+Z.w[1][j])<<" "<<Q->H0+Q->DH*(Z.k[2][j]+Z.w[2][j])<<" "<<u[j]/20<<'\n';
        }
        for(int e=0;e<NE;e++){
            auto& T=Q->TN[e];
            auto& p=Q->G.other[e];
            double u[Fine::NW];
            for(int j=0;j<Q->NW;j++){
                double v=T[L][j];
                for(int l=0;l<L;l++)v+=Q->coef[E+e][l]*T[l][j];
                u[j]=v;
            }
            Q->softmax(u,Q->NW,sig);
            for(int j=0;j<Q->NW;j++)if(u[j]>1e-14)
                s<<-1<<" "<<p.i<<" "<<p.j<<" "<<-1/T[L][j]<<" 0 0 "<<u[j]/20<<'\n';
        }
    }
}
