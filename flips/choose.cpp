#include "../frontier/domain.h"
#include "settings.h"
#include <map>
int main(int argc,char **argv){
 if(argc!=5)return 2;
 string dir=argv[1],out=argv[2];int rounds=atoi(argv[3]),steps=atoi(argv[4]);
 prepare();
 int id,m;string wd,tag;
 while(cin>>tag>>id>>wd>>m){
    setup(wd);
    set<int> weak,all;
    for(int k=0;k<m;k++){int e;cin>>e;weak.insert(e);}
    if(!assemble_flat(py.G,weak,all))abort();
    for(int e:all)py.bounds[e]={e<69?.910:.925,1.175};
    py.grids();
    py.loadparams(load(dir+"/"+to_string(id)));
    double t0=ms(),old=py.rescore(valid,-1,1);
    double test=old;
    Vec best=py.x;
    for(int j=0;j<=rounds&&test<.010;j++){
      int slot=min(j,5);
      if(j>=6)for(int f=0;f<F;f++)for(int k=0;k<FT;k++)for(int i=0;i<80;i++)tables[f].v[k][i]=tables[f].v[k][i+16];
      bool full=j>=rounds-4||j%5==4;
      double t=py.rescore(full?valid:medium,16*slot,16);
      if(t<-90)break;
      if(full&&t>test){test=t;best=py.x;}
      if(j>=rounds||test>.010)break;
      py.prox=.00045;
      py.fit(.000018*pow(.009,double(j)/rounds),steps);
    }
    py.features(best);
    cout<<tag<<" "<<id<<" "<<setprecision(9)<<old<<" "<<test<<" "<<int(ms()-t0)<<endl;
    ofstream dest(out+"/"+tag,ios::binary);
    dest.write((const char*)&py.par,sizeof py.par);dest.close();
 }
 return 0;
}
