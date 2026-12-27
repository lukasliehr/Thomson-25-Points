#include "../frontier/domain.h"
// Numerical proximity search, never used in the checker.
int main(int argc,char **argv){
 if(argc!=7)return 2;
 string dir=argv[1],out=argv[2];int steps=atoi(argv[3]),rounds=atoi(argv[4]);double accel=atof(argv[5]);int mode=atoi(argv[6]);
 if(mode==0)prepare();
 else{medium.make(15);append_cap(medium,70);valid.make(10);append_cap(valid,84);}
 int id;string word;
 while(cin>>id>>word){
    setup(word);py.loadparams(load(dir+"/"+to_string(id)));
    double t0=ms(),old=py.rescore(valid,-1,1);
    double test=old;
    Vec best=py.x,prev=py.x;
    int bad=0;
    for(int j=0;j<=rounds;j++){
      int slot=min(j,5);
      if(j>=6)for(int f=0;f<F;f++)for(int k=0;k<FT;k++)for(int i=0;i<80;i++)tables[f].v[k][i]=tables[f].v[k][i+16];
      bool full=j>=rounds-5||j%4>=2;
      if(j%16==0){py.x=best;prev=py.x;}
      double v=py.rescore(full?valid:medium,16*slot,16);
      if(full&&v>test){test=v;best=py.x;bad=0;}
      if(test>.0048||j>=rounds)break;
      if(v<test-.015){py.x=best;prev=py.x;bad++;}
      if(j%16>=2 && j%16<=12 && j+3<rounds){
        Vec z=py.x;
        double w=accel;
        if(v<test-.004)w*=.3;
        for(int k=0;k<D;k++)py.x[k]+=w*(z[k]-prev[k]);
        for(int k=DM;k<D;k+=NC)for(int q=0;q<3+K;q++)py.x[k+q]=max(0.,py.x[k+q]);
        prev=z;
      }else prev=py.x;
      py.prox=.0005;
      double t=(j%16)/15.;
      py.fit(.000005*pow(.035,t)*pow(.36,double(j)/rounds),steps);
      if(j%4==3)cerr<<id<<" "<<j<<" "<<v<<" "<<test<<" "<<(ms()-t0)*.001<<endl;
    }
    py.features(best);
    cout<<id<<" "<<setprecision(9)<<old<<" "<<test<<" "<<(test-old)<<" "<<int(ms()-t0)<<endl;
    ofstream dest(out+"/"+to_string(id),ios::binary);
    dest.write((const char*)&py.par,sizeof py.par);dest.close();
 }
 return 0;
}
