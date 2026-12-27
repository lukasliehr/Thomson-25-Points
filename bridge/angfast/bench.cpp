#include "fine.h"
#include <iomanip>
static double cpu(){return double(clock())/CLOCKS_PER_SEC;}

struct Run {
    Fine& q;
    string prefix;
    bool loud=angSetting("VERBOSE",0);
    Run(Fine& q,const string& prefix):q(q),prefix(prefix){}

    void dump(const string& out) {
        ofstream(prefix+out+".raw",ios::binary).write((const char*)&q.par,sizeof q.par);
        if(q.angActive){
            ofstream stream(prefix+out+".ang");
            stream<<setprecision(17)<<q.angState.size<<'\n';
            for(double z:q.angState.knot)stream<<z<<" ";
            stream<<'\n';
            for(int i=0;i<q.angState.size;i++){
                auto& a=q.angSaved.atom[i];stream<<a.target<<" "<<a.weight;
                for(auto z:a.lambda)stream<<" "<<z;
                for(auto z:a.offset)stream<<" "<<z;
                stream<<'\n';
            }
        }
#ifdef DIAG
        if(q.diagActive){
            ofstream stream(prefix+out+".geom");
            stream<<setprecision(17)<<q.diagState.count<<'\n';
            for(auto& h:q.diagState.edge){
                stream<<h.other<<" "<<h.a0<<" "<<h.c;
                for(auto& row:h.r)for(double x:row)stream<<" "<<x;
                for(double x:h.axis)stream<<" "<<x;
                for(double x:h.shift)stream<<" "<<x;
                for(double x:h.knots)stream<<" "<<x;
                for(double x:h.eta)stream<<" "<<x;
                stream<<'\n';
            }
        }
#endif
    }

    void stage(string key,int steps,int rounds,double u,double v,double shrink=0.) {
        double calc=0,search=0,value=0,started=cpu();
        for(int i=0;i<=rounds;i++){
            double t=cpu();
            value=q.rescore(true,i!=rounds);
            search+=cpu()-t;
            if(loud&&i%5==0)cout<<"iteration "<<i<<" score "<<value<<endl;
            if(i==rounds)break;
            q.prox=angSetting("PROX",.0004)+shrink*pow(.78,i);
            t=cpu();
            q.fit(u*pow(v/u,i/max(1.,rounds-1.)),steps);
            calc+=cpu()-t;
        }
        double elapsed=cpu()-started;
        double beta=0;for(auto y:q.beta)beta+=y;
        int n=0,s=0;
        if(q.angActive)for(auto& t:q.angEval){s+=t.count;n=max(n,t.count);}
        cout<<setprecision(9)<<prefix<<key<<" score "<<value<<" beta "<<beta<<" CPU "<<elapsed<<" fit "<<calc<<" maxima "<<search
            <<" init "<<q.angInitSeconds<<" record "<<q.angRecordSeconds<<" local "<<double(s)/F<<" peak "<<n<<endl;
        dump(key);
    }
};
int main(int argc,char** argv){
    if(argc<4)return 2;
    string dir=argv[1],prefix=argv[2],init=argv[3],word;
    ifstream input(dir+".domain");input>>word;
    Interval box[E];
    for(auto& b:box){int l,h;input>>l>>h;b={l*.001,h*.001};}
    auto Q=make_unique<Fine>();auto& q=*Q;
    if(!input||!q.build(word,dir+".ref"))return 3;
    q.region(box);
    Params p;
    if(!ifstream(init,ios::binary).read((char*)&p,sizeof p))return 4;
    q.load(p);
    Run run(q,prefix);
    run.stage("",angSetting("STEPS",150),angSetting("ROUNDS",25),angSetting("START",2.e-5),angSetting("END",1.e-6),angSetting("PROX0",.004));
    auto x=q.x;
    vector<Fine::Sample> raw[F];
    int windows[NE][2];
    memcpy(windows,q.window,sizeof windows); for(int f=0;f<F;f++)raw[f]=q.sel[f];
    int stage=q.round;
    for(int ii=4;ii<argc;ii++){
        q.x=x;q.round=stage;
        memcpy(q.window,windows,sizeof windows); for(int f=0;f<F;f++)q.sel[f]=raw[f];
        q.angActivate({});
#ifdef DIAG
        q.diagAttach({});
#endif
        q.angInitSeconds=q.angRecordSeconds=0;
        string mode=argv[ii];int a,b,d;
        if(sscanf(mode.c_str(),"%d.%d.%d",&a,&b,&d)!=3)return 5;
        if(a){
            q.opts.degree=a;q.opts.locality=b;
            q.angInit(angSetting("SIG",2.e-6),angSetting("OBSERVE",35));
        }
#ifdef DIAG
        if(d){
            q.diagScale=angSetting("D_SCALE",1.);
            q.diagInit(d,angSetting("SIG",2.e-6),angSetting("RIDGE",.001),angSetting("OFFSET",.09));
        }
#else
        if(d)return 7;
#endif
        run.stage("."+mode,angSetting("STEP2",130),angSetting("ROUND2",20),angSetting("START2",6.e-6),angSetting("END2",7.e-7));
    }
    return 0;
}
