#define main local_branch_search
#include "../frontier/tree.cpp"
#undef main
#include "../frontier/domain.h"
// Numerical proposal: strongly branch over a few conflicting edges.
int main(int argc,char**argv){
   if(argc!=9)return 2;
   string dir=argv[1];root=argv[2];int top=atoi(argv[3]),steps=atoi(argv[4]);goal=atof(argv[5]);int nround=atoi(argv[6]);
   string name=argv[7];
   int id=stoi(name),idx;string word;
   ifstream all(argv[8]);while(all>>idx>>word&&idx!=id){}
   if(!all||idx!=id)abort();
   prepare();setup(word);constraints(dir,name);
   Estimate init;
   init.p=load(dir+"/"+name+".raw");
   auto q=choices(init.p);
   cout<<setprecision(10);
   for(int it=0;it<min(top,int(q.size()));it++){
      Cut cut=q[it];
      auto old=py.bounds[cut.e]; double worst=99;
      auto path=name+"x"+to_string(cut.e);
      for(int s=0;s<2;s++){
          if(s==0)py.bounds[cut.e].b=cut.t*.001;else py.bounds[cut.e].a=cut.t*.001;
          auto est=maximize(init.p,nround,steps,.000004);
          worst=min(worst,est.score);
          save(path+char('0'+s),est);
          cout<<name<<" "<<cut.e<<" "<<cut.t<<" "<<s<<" "<<est.score<<" "<<ms()*.001<<endl;
          py.bounds[cut.e]=old;
      }
      if(worst>goal)break;
   }
}
