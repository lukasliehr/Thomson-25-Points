#include "fit.h"
#include <cstring>
#include <iomanip>
struct Old{double y[L][N][R],lam[N],m[E][5];};
void load(string dir,int id){
   Old t;Params p{};
   ifstream f(dir+"/"+to_string(id),ios::binary);
   if(!f.read((char*)&t,sizeof t))abort();
   memcpy(p.t,t.y,sizeof t.y);memcpy(p.lam,t.lam,sizeof t.lam);
   for(int i=0;i<E;i++)for(int j=0;j<5;j++)p.m[i][j+(j>=3?K:0)]=t.m[i][j];
   py.loadparams(p);
}
int main(int argc,char**argv){
    if(argc!=5)return 2;
    string dir=argv[1],out=argv[2];
    int it=atoi(argv[3]),rounds=atoi(argv[4]);
    coarse.make(40);medium.make(20);valid.make(10);
    int id;string word;
    while(cin>>id>>word){
       if(!py.G.parse(word))abort();
       py.init(.4);py.reset();py.grids();py.table=tables;py.nf=1;load(dir,id);
       int valsteps=3;
       double t0=ms(),old=py.rescore(medium,-1,1);
       double test=-999;
       Params best{};
       for(int j=0;j<=rounds;j++){
          int slot=min(j,5);
          if(j>=6)for(int f=0;f<F;f++)for(int k=0;k<FT;k++)for(int i=0;i<80;i++)tables[f].v[k][i]=tables[f].v[k][i+16];
          bool full=j>rounds-valsteps;
          double t=py.rescore(j<1?coarse:full?valid:medium,16*slot,16);
          if(t<-90)break;
          if(full&&t>test){test=t;best=py.par;}
          if(j>=rounds)break;
          py.prox=.0001;
          double quick=py.fit(.000008*pow(.019,double(j)/rounds),it);
#ifdef TRACE
          cerr<<id<<" "<<j<<" "<<t<<" "<<quick<<" "<<(ms()-t0)<<endl;
#endif
       }
       if(test<-90)continue;py.par=best;
       cout<<id<<" "<<setprecision(9)<<old<<" "<<test<<" "<<(test-old)<<" "<<int(ms()-t0)<<endl;
       ofstream file(out+"/"+to_string(id),ios::binary); file.write((char*)&py.par,sizeof py.par);
    }
    return 0;
}
