#include "../consistency/fit.h"
#include <iomanip>
#include <filesystem>
using namespace std;
string root;
int trials=0,cap=80;
double goal=.004;
struct Cut { int e,t; double rank;};
struct Estimate {
    Params p;
    double score;
};
double time0;
void save(const string &name,const Estimate &s){
   ofstream out(root+"/"+name+".raw",ios::binary);
   out.write((const char*)&s.p,sizeof s.p);
}
Estimate maximize(const Params& start,int rounds,int steps,double sig=.000007){
   py.grids();
   py.loadparams(start);
   Estimate best;
   best.p=start;
   best.score=py.rescore(valid,-1,1);
   for(int j=0;j<=rounds;j++){
      int slot=min(j,5);
      if(j>=6)for(int f=0;f<F;f++)for(int k=0;k<FT;k++)for(int i=0;i<80;i++)tables[f].v[k][i]=tables[f].v[k][i+16];
      bool full=j>=rounds-2 || j%8==7;
      double t=py.rescore(full?valid:medium,16*slot,16);
      if(t<-90)break;
      if(full&&t>best.score){best.score=t;best.p=py.par;}
      if(j>=rounds||best.score>goal*2)break;
      py.prox=.0004;
      py.fit(sig*pow(.02,double(j)/rounds),steps);
   }
   return best;
}
vector<Cut> choices(const Params& p){
    py.loadparams(p);
    Solver::Peaks peaks;
    py.rescore(valid,-1,1,&peaks);
    vector<Cut> list;
    for(int e=0;e<69;e++){
      double a=peaks.best[e][0],b=peaks.best[e][1];
      if(abs(a-b)<.035)continue;
      int cut=10*int(round(50*(a+b)));
      if(cut>1000*py.bounds[e].a+20&&cut<1000*py.bounds[e].b-20)
        list.push_back({e,cut,abs(a-b)});
    }
    sort(list.begin(),list.end(),[](auto&x,auto&y){return x.rank>y.rank;});
    return list;
}
bool tree(const string&name,Estimate start,int depth,int steps,int level=0){
  if(++trials>cap)return false;
  auto &s=start;
  if(level>0&&s.score<goal)s=maximize(s.p,8,steps);
  if(s.score<goal && s.score>-.004)s=maximize(s.p,13,int(1.7*steps),.000005);
  save(name,s);
  cout<<name<<" "<<s.score<<" "<<(ms()-time0)*.001<<"s"<<endl;
  if(s.score>=goal || (depth==0 && s.score>.0017)) {
    ofstream out(root+"/"+name+".node");out<<"L "<<setprecision(12)<<s.score<<endl;
    return true;
  }
  if(depth<=0||s.score<-.020)return false;
  vector<Cut> q=choices(s.p);if(q.empty())return false;
  Cut cut=q.front();
  auto orig=py.bounds[cut.e];
  cout<<"split "<<name<<" "<<cut.e<<" "<<cut.t<<" "<<cut.rank<<endl;
  {ofstream out(root+"/"+name+".node");out<<"S "<<cut.e<<" "<<cut.t<<endl;}
  py.bounds[cut.e].b=cut.t*.001;
  bool left=tree(name+"0",s,depth-1,steps,level+1);
  py.bounds[cut.e]=orig;
  if(!left)return false;
  py.bounds[cut.e].a=cut.t*.001;
  bool right=tree(name+"1",s,depth-1,steps,level+1);
  py.bounds[cut.e]=orig;
  return right;
}
int main(int argc,char**argv){
   if(argc<5)return 2;
   string dir=argv[1];root=argv[2];int depth=atoi(argv[3]),steps=atoi(argv[4]);
   if(argc>5)goal=atof(argv[5]);if(argc>6)cap=atoi(argv[6]);
   medium.make(20);valid.make(10);
   int id;string word;
   while(cin>>id>>word){
     if(!py.G.parse(word))abort();
     py.init(.4);py.reset();py.grids();py.table=tables;py.nf=1;
     Estimate start;
     ifstream file(dir+"/"+to_string(id),ios::binary);
     if(!file.read((char*)&start.p,sizeof start.p))continue;
     py.loadparams(start.p);
     time0=ms();trials=0;start.score=py.rescore(valid,-1,1);
     string name=to_string(id)+"_";
     bool pass=tree(name,start,depth,steps);
     cout<<"done "<<name<<" "<<pass<<" "<<trials<<" "<<(ms()-time0)*.001<<endl;
   }
    return 0;
}
