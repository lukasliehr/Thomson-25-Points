#include "model.h"
#include <iomanip>
#include <chrono>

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
#ifdef HINGE
    ifstream atoms(argv[4]);
    Q->lift.initialize(Q->G,atoms,&Q->x[DX]);
    Q->cache();
#else
    Q->lift.initialize(Q->G,input,&Q->x[DX]);
#endif
    if(setting("LOAD",0))ifstream(init+".extra",ios::binary).read((char*)&Q->x[DX],sizeof(double)*MAX_EXTRA);
    int rounds=setting("ROUNDS",25), steps=setting("STEPS",150);
    double sig0=setting("START",1e-4), sig1=setting("END",1e-6);
    auto st=clock();
    for(int k=0;k<=rounds;k++){
        double t=sig0*pow(sig1/sig0,min(1.,1.35*k/max(1,rounds)));
        Q->lift.barrier=t*setting("BAR",.1);
        double score=Q->rescore(24,(k%5)&&k<rounds);
        double b=0;
        for(auto x:Q->par.beta)b+=x;
        cout<<k<<" sig "<<t<<" score "<<setprecision(9)<<score<<" beta "<<b<<" logdet "<<Q->lift.logdet<<" CPU "<<(clock()-st)*1./CLOCKS_PER_SEC<<endl;
        if(k==rounds){ofstream(out,ios::binary).write((char*)&Q->par,sizeof p);ofstream(out+".extra",ios::binary).write((char*)&Q->x[DX],sizeof(double)*MAX_EXTRA);
#ifndef HINGE
             ofstream a(out+".coeff",ios::binary);
             a.write((char*)Q->lift.M,sizeof Q->lift.M);
             a.write((char*)Q->lift.B,sizeof Q->lift.B);
             a.write((char*)Q->lift.S,sizeof Q->lift.S);
#endif
             break;}
        Q->prox=setting("PROX",.0005)+setting("PROX0",.05)*pow(.75,k);
        if(!k&&setting("DIFF",0)){
            Vec g,tmp; double s=Q->eval(Q->x,g,t);
            double best=0;
            for(int i=DX;i<DX+Q->lift.nv;i++){
                double h=2e-6;Q->x[i]+=h;double a=Q->eval(Q->x,tmp,t);Q->x[i]-=2*h;double b=Q->eval(Q->x,tmp,t);Q->x[i]+=h;
                double e=abs((a-b)/(2*h)-g[i]);if(e>best){best=e;cerr<<i-DX<<" "<<g[i]<<" "<<(a-b)/(2*h)<<" diff "<<best<<endl;}
            }
        }
        Q->fit(t,steps);
    }
}
