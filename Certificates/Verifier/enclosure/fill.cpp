#include <map>
#include "../frontier/domain.h"
using namespace std;
string root;
int limit=31,depthmax=10,id,visited;
double goal=.0030,initTime;
struct Fit{
    Params p;
    double score;
};
double optimize(Fit &v,int rounds,int steps,double sig=.000003) {
    py.grids();py.loadparams(v.p);
    v.score=py.rescore(valid,-1,1);
    for(int j=0;j<=rounds&&v.score<goal;j++){
        int slot=min(j,5);
        if(j>=6)for(int f=0;f<F;f++)for(int k=0;k<FT;k++)for(int i=0;i<80;i++)tables[f].v[k][i]=tables[f].v[k][i+16];
        bool full=j>=rounds-2||(j>=4&&j%5==4);
        double t=py.rescore(full?valid:medium,16*slot,16);
        if(t<-90)break;
        if(full&&t>v.score){v.score=t;v.p=py.par;}
        if(j>=rounds||v.score>=goal)break;
        py.prox=.0005;
        py.fit(sig*pow(.02,double(j)/rounds),steps);
    }
    return v.score;
}
void save(const string &node,const Fit&x){
    ofstream b(root+"/"+node+".raw",ios::binary);
    b.write((const char*)&x.p,sizeof x.p);
}
struct Cut{int e,bound;double merit;};
#include "alternatives.h"
vector<Cut> candidates(Fit&v){
    py.loadparams(v.p);Solver::Peaks peaks;
    py.rescore(valid,-1,1,&peaks);
    vector<Cut> cuts;
    for(int e=0;e<69;e++){
        auto [l,h]=py.bounds[e];if(h-l<.40)continue;
        double a=peaks.best[e][0],b=peaks.best[e][1];
        int t=10*int(round(50*(a+b)));
        if(abs(a-b)>.03&&t>1000*l+50&&t<1000*h-50)
            cuts.push_back({e,t,abs(a-b)+.02*min(1.,(t-750.)/130)});
    }
    sort(cuts.begin(),cuts.end(),[](auto a,auto b){return a.merit>b.merit;});
    if(cuts.size()>=2)return cuts; return extras(cuts);
}
bool visit(string node, Fit& v,int depth) {
    if(++visited>limit)return false;
    if(v.score<goal && v.score>-.005)optimize(v,10,140,.000002);
    if(v.score<goal && v.score>.0004)optimize(v,8,160,.000001);
    save(node,v);
    cout<<node<<" "<<v.score<<" "<<(ms()-initTime)*.001<<"s"<<endl;
    if(v.score>=goal){
        ofstream(root+"/"+node+".node")<<"L "<<setprecision(12)<<v.score<<"\n";
        return true;
    }
    if(depth>=depthmax||v.score<-.020)return false;
    vector<Cut> cuts=candidates(v);
    if(cuts.empty())return false;
    double best=-999;Cut chosen{};
    auto branch=make_unique<Fit[]>(2);
    int seen=0;
    for(auto c:cuts) {
        if(++seen>(depth==0?6:4))break;
        auto pair=make_unique<Fit[]>(2);
        auto b=py.bounds[c.e];double q=c.bound*.001;
        for(int h=0;h<2;h++){
            pair[h].p=v.p;
            if(h==0)py.bounds[c.e].b=q;else py.bounds[c.e].a=q;
            optimize(pair[h],depth==0?7:5,85,.0000035);py.bounds[c.e]=b;
        }
        double x=pair[0].score,y=pair[1].score;
        double value=min(x,y)+.38*min(max(x,y),goal+.001);
        if(value>best||(x>=goal&&y>=goal)){chosen=c;best=value;branch=move(pair);}
        if(min(x,y)>=goal)break;
        if(seen>=2&&min(x,y)>v.score+.003&&max(x,y)>goal)break;
    }
    auto [e,t,z]=chosen;
    ofstream(root+"/"+node+".node")<<"S "<<e<<" "<<t<<"\n";
    cout<<"split "<<node<<" "<<e<<" "<<t<<" "<<branch[0].score<<" "<<branch[1].score<<endl;
    auto b=py.bounds[e];
    for(int h=0;h<2;h++){
        if(h==0)py.bounds[e].b=.001*t;else py.bounds[e].a=.001*t;
        bool okay=visit(node+char(48+h),branch[h],depth+1);
        py.bounds[e]=b;
        if(!okay)return false;
    }
    return true;
}

int main(int argc,char**argv){
   if(argc!=7)return 2;
   root=argv[1];goal=atof(argv[2]);limit=atoi(argv[3]);depthmax=atoi(argv[4]);
   prepare();string name,word;
   ifstream all(argv[5]);map<int,string> words;int key;
   while(all>>key>>word)words[key]=word;
   while(cin>>name){
       id=stoi(name);setup(words.at(id));visited=0;
       constraints(root,name);
       string label=name.substr(0,name.size()-1);
       Fit start{load(root+"/"+label+".raw"),0};
       py.loadparams(start.p);initTime=ms();start.score=py.rescore(valid,-1,1);
       if(start.score<goal)optimize(start,9,atoi(argv[6]),.0000035);
       bool done=visit(name,start,0);
       cout<<"done "<<name<<" "<<done<<" "<<visited<<" "<<(ms()-initTime)*.001<<endl;
   }
   return 0;
}
