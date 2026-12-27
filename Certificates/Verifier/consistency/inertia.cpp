#define main searchmain
#include "search.cpp"
#undef main
int main(int argc,char**argv){
    if(argc!=6)return 2;
    string dir=argv[1],out=argv[2];
    int it=atoi(argv[3]),rounds=atoi(argv[4]);double momentum=atof(argv[5]);
    coarse.make(40);medium.make(20);valid.make(10);
    int id;string word;
    while(cin>>id>>word){
       if(!py.G.parse(word))abort();
       py.init(.4);py.reset();py.grids();py.table=tables;py.nf=1;load(dir,id);
       double t0=ms(),old=py.rescore(medium,-1,1);
       double test=-999;
       Params best{};
       Vec prev=py.x;
       for(int j=0;j<=rounds;j++){
          int slot=min(j,5);
          if(j>=6)for(int f=0;f<F;f++)for(int k=0;k<FT;k++)for(int i=0;i<80;i++)tables[f].v[k][i]=tables[f].v[k][i+16];
          bool full=j>=rounds-3||j%10==9;
          double t=py.rescore(full?valid:medium,16*slot,16);
          if(t<-90)break;
          if(full&&t>test){test=t;best=py.par;}
          if(j>=rounds)break;
          if(j>2 && j<rounds-2){
             Vec w=py.x;
             for(int k=0;k<D;k++)py.x[k]+=momentum*(w[k]-prev[k]);
             for(int k=DM;k<D;k+=NC)for(int z=0;z<3+K;z++)py.x[k+z]=max(0.,py.x[k+z]);
             prev=w;
          }else prev=py.x;
          py.prox=.0004;
          double quick=py.fit(.000021*pow(.012,double(j)/rounds),it);
#ifdef TRACE
          if(full||j<3||j%3==2)cerr<<id<<" "<<j<<" "<<t<<" "<<quick<<" "<<(ms()-t0)<<endl;
#endif
       }
       if(test<-90)continue;
       cout<<id<<" "<<setprecision(9)<<old<<" "<<test<<" "<<(test-old)<<" "<<int(ms()-t0)<<endl;
       ofstream file(out+"/"+to_string(id),ios::binary); file.write((char*)&best,sizeof best);
    }
}
