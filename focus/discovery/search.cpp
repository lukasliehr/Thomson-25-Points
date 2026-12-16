#include "domain.h"
double target[69],other[69],shape[69];
double penalty;
void init_cost(int id, double b,double mix=0){
  int i,j,h;
  ifstream f("t"+to_string(id)),g("t"+to_string(id?0:1));
  penalty=b;offset=0;
  for(int e=0;e<69;e++){
    f>>i>>j>>h;target[e]=h*1e-8;
    g>>i>>j>>h;other[e]=h*1e-8;
    shape[e]=(1-mix)*target[e]+mix*other[e];
    quad[e]=b*2./3;lin[e]=-2*b*shape[e];
    offset+=b*(1./3+shape[e]*shape[e]);
  }
}
double fitjob(Params &start,int rounds,int steps,double sig=.000007,double decay=.02,bool verbose=true){
    py.grids();
    py.loadparams(start);
    double best=py.rescore(valid,-1,1);
    auto last=py.x;
    for(int j=0;j<=rounds;j++){
      int slot=min(j,5);
      if(j>=6)for(int f=0;f<F;f++)for(int k=0;k<FT;k++)for(int i=0;i<80;i++)tables[f].v[k][i]=tables[f].v[k][i+16];
      bool full=j>=rounds-4 || j%6>=3;
      double t=py.rescore(full?valid:medium,16*slot,16);
      if(t<-90)break;
      if(full&&t>best){best=t;start=py.par;}
      if(verbose)cout<<"it "<<j<<" "<<-t/penalty<<" "<<-best/penalty<<" cpu "<<ms()/1000<<endl;
      if(j>=rounds)break;
      py.prox=.0004;
      py.fit(sig*pow(decay,double(j)/rounds),steps);
    }
    return -best/penalty;
}
void setupcase(int id=0){
    int q=id<=1?430:id;
    string word;ifstream a("../graphs/fullerenes.txt");
    int i;while(a>>i>>word&&i!=q){}
    if(!a||i!=q)abort();
    setup(word);
}
#ifndef LIBRUN
int main(int argc,char**argv){
    if(argc<7)return 1;
    int id=atoi(argv[1]); setupcase(id);
    prepare();double mix=argc>7?atof(argv[7]):0;
    init_cost(id,atof(argv[2]),mix);
    auto p=load(argv[3]);
    double g=fitjob(p,atoi(argv[5]),atoi(argv[6]));
    ofstream f(argv[4],ios::binary);f.write((char*)&p,sizeof p);
    cout<<"result "<<g<<" cpu "<<ms()/1000<<endl;
}
#endif
