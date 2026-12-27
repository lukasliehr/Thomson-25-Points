// Compare the number of leaves when selected internal nodes of a fixed
// baseline tree are refit from the stored parameters. No leaf is verified here.
#define main bench_entry
#include "bridge/angfast/bench.cpp"
#undef main
#include <filesystem>
static string path,folder,word;
static int visits=0,leaves=0,pruned=0,trials=0,closures=0;
static double started=0,fitCPU=0;
static double goal=angSetting("GOAL",.00035);
static unique_ptr<Fine> Q;
static int degree=angSetting("DEG",2),diag=angSetting("DIAGCOUNT",8);
static int bs=angSetting("BSTEP",72),bn=angSetting("BASE",2);
static int ss=angSetting("STEP2",110),sn=angSetting("ROUND2",10);
static double attempt(const string& key,const Interval* box){
    Params p;
    if(!ifstream(path+"/"+key+".raw",ios::binary).read((char*)&p,sizeof p))abort();
    auto& q=*Q;
    q.region(box);
    q.prune();
    q.angActivate({});
#ifdef DIAG
    q.diagAttach({});
#endif
    q.load(p);
    double t=cpu();
    double control=q.rescore(true,false);
    if(control<-angSetting("THRESHOLD",.007))return control;
    for(int i=0;i<bn;i++){
        q.prox=angSetting("PROX",.0006)+(i?0:.003);
        q.fit(angSetting("START",2.e-6),bs);
        q.rescore(true,true);
    }
    if(degree)q.angInit(angSetting("SIG",1.6e-6),angSetting("OBSERVE",30));
#ifdef DIAG
    if(diag)q.diagInit(diag,angSetting("SIG",1.6e-6),angSetting("RIDGE",.001),.09);
#endif
    double u=0;
    for(int i=0;i<sn;i++){
        q.prox=angSetting("PROX2",.0004);
        q.fit(3.e-6*pow(.25,i/max(1.,sn-1.)),ss);
        bool quick=i<sn-1;
        u=q.rescore(true,quick);
        if(quick&&u>=goal)u=q.rescore(true,false);
        if(u>=goal)break;
        if(i==sn/2 && u<-.0035)break;
    }
    if(u<goal&&u>goal-angSetting("POLISH",.001)){
        for(int i=0;i<5;i++){
            q.fit(6.e-7,150);
            u=q.rescore(true,i<4);
            if(i<4&&u>=goal)u=q.rescore(true,false);
            if(u>=goal)break;
        }
    }
    if(u>=goal){
        Run run(*Q,folder+"/"+key);run.dump("");
        ofstream dom(folder+"/"+key+".domain");dom<<word<<'\n';
        for(int i=0;i<E;i++)dom<<lround(box[i].a*1000)<<" "<<lround(box[i].b*1000)<<'\n';
    }
    double elapsed=cpu()-t;
    cout<<"try "<<key<<" old "<<control<<" new "<<u<<" CPU "<<elapsed<<endl;
    fitCPU+=elapsed;trials++;
    return u;
}

static int count(const string& key){
    ifstream in(path+"/"+key+".node");
    string tag;in>>tag;
    if(tag=="L")return 1;
    if(tag!="S")abort();
    return count(key+"0")+count(key+"1");
}

static void visit(const string& key,Interval* box){
    ifstream in(path+"/"+key+".node");
    string tag;in>>tag;visits++;
    if(tag=="L"){leaves++;return;}
    int e,t;if(tag!="S"||!(in>>e>>t))abort();
    if(attempt(key,box)>=goal){
        int n=count(key);
        cout<<"close "<<key<<" replaced "<<n<<endl;
        pruned+=n-1;leaves++;closures++;
        return;
    }
    auto whole=box[e];
    box[e].b=.001*t;visit(key+"0",box);
    box[e]=whole;box[e].a=.001*t;visit(key+"1",box);box[e]=whole;
}
int main(int argc,char** argv){
    if(argc!=3)return 2;
    string prefix=argv[1];path=prefix+".tree";folder=prefix+"."+argv[2];
    if(!filesystem::create_directories(folder))return 3;
    ifstream input(prefix+".domain");input>>word;
    Interval box[E];for(auto& b:box){int a,c;input>>a>>c;b={.001*a,.001*c};}
    Q=make_unique<Fine>();
    if(!input||!Q->build(word,prefix+".ref"))return 4;
    int n=count("r");
    started=cpu();
    visit("r",box);
    if(n!=leaves+pruned)abort();
    cout<<"total "<<prefix<<" before "<<n<<" after "<<leaves<<" trials "<<trials<<" successes "<<closures
        <<" CPU "<<cpu()-started<<" fitting "<<fitCPU<<endl;
    return 0;
}
