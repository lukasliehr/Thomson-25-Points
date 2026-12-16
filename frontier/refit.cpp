#include <map>
#include "domain.h"
int main(int argc,char**argv){
   if(argc!=6)return 2;
   string dir=argv[1],out=argv[2];int steps=atoi(argv[3]),rounds=atoi(argv[4]);
   prepare();
   std::map<int,string> words;int id;string word;
   ifstream all(argv[5]);while(all>>id>>word)words[id]=word;
   string name;
   while(cin>>name) {
     setup(words.at(stoi(name)));constraints(dir,name);
     py.loadparams(load(dir+"/"+name+".raw"));
     double t0=ms(),old=py.rescore(valid,-1,1),score=old;
     Params best=py.par;
     for(int j=0;j<=rounds;j++){
       if(j>=6)for(int f=0;f<F;f++)for(int k=0;k<FT;k++)for(int i=0;i<80;i++)tables[f].v[k][i]=tables[f].v[k][i+16];
       int slot=min(j,5);
       bool full=j>=rounds-4||j%5==4;
       double t=py.rescore(full?valid:medium,16*slot,16);
       if(full&&t>score){best=py.par;score=t;}
       if(j==rounds||score>.006)break;
       py.prox=.0001;
       py.fit(.000004*pow(.027,double(j)/rounds),steps);
     }
     cout<<setprecision(10)<<name<<" "<<old<<" "<<score<<" "<<(ms()-t0)*.001<<"s"<<endl;
     ofstream b(out+"/"+name+".raw",ios::binary);b.write((char*)&best,sizeof best);
     ofstream n(out+"/"+name+".node");n<<"L "<<setprecision(14)<<score<<endl;
   }
}
