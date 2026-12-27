// Carry one fitted set of closure directions over the exact existing cuts.
// The current parameter vector and selected triangles form the warm start.
// Unclosed terminal nodes fall back on the baseline proposal.
#define main bench_entry
#include "bridge/angfast/bench.cpp"
#undef main
#include <filesystem>

struct Walk {
    Fine q;
    string prefix,tree,folder,word;
    Interval box[E];
    int visited=0, leaves=0, inherited=0, misses=0;
    int steps=int(angSetting("STEP2",100)), rounds=int(angSetting("ROUND2",6));
    int degree=int(angSetting("DEG",2)),diag=int(angSetting("DIAGCOUNT",8));
    int maxDepth=int(angSetting("MAXDEPTH",20));
    int adjust=int(angSetting("ADJUST",0)),reserve=int(angSetting("RESERVE",4));
    double mix=angSetting("MIX",.35),diagmix=angSetting("DIAGMIX",.3);
    int fresh=int(angSetting("FRESH",0));
    double goal=angSetting("GOAL",.00035), begin=0, effort=0, scan=0;
    bool loud=angSetting("LOUD",1);

    double rescore(bool quick){
        auto t=cpu();double m=q.rescore(true,quick);scan+=cpu()-t;return m;
    }
    void fit(double sig,int count){
        double t=cpu();q.fit(sig,count);effort+=cpu()-t;
    }
    double stage(int n, int steps, double start, double end){
        double score=rescore(false);
        for(int i=0;i<n&&score<goal;i++){
            q.prox=angSetting("PROX",.0004);
            fit(start*pow(end/start,i/max(1.,n-1.)),steps);
            bool quick=i+1!=n;
            score=rescore(quick);
            if(quick&&score>=goal)score=rescore(false);
        }
        return score;
    }
    void record(const string& key,double score,bool fallback){
        ++leaves; inherited+=!fallback;misses+=fallback;
        if(!fallback){
            Run run(q,folder+"/"+key);run.dump("");
            ofstream dom(folder+"/"+key+".domain");dom<<word<<'\n';
            for(auto b:box)dom<<lround(b.a*1000)<<" "<<lround(b.b*1000)<<'\n';
        }
        if(fallback&&fresh)ofstream(folder+"/"+key+".seed",ios::binary).write((const char*)&q.par,sizeof q.par);
        ofstream(folder+"/"+key+".node")<<(fallback?"B":"L")<<" "<<score<<'\n';
    }
    void refresh(int n){
        if(!n||!adjust||n%adjust)return;
        if(q.angActive)q.angRefocus(1.7e-6,angSetting("OBSERVE",35),mix,reserve);
#ifdef DIAG
        if(q.diagActive&&diagmix>0){
            q.unpack(q.x);q.diagStore();auto old=q.diagState;
            q.diagInit(diag,1.7e-6,angSetting("RIDGE",.001),.09);
            auto add=[&](double& z,double v){z+=diagmix*(v-z);};
            for(int i=0;i<E;i++){
                auto& p=old.edge[i];auto& u=q.diagState.edge[i];
                double norm=0;
                for(int j=0;j<3;j++){
                    add(p.axis[j],u.axis[j]);norm+=p.axis[j]*p.axis[j];
                    add(p.r[0][j],u.r[0][j]+u.r[1][j]*(p.a0-u.a0));
                    add(p.r[1][j],u.r[1][j]);
                }
                for(double& z:p.axis)z/=sqrt(norm);
                add(p.shift[0],u.shift[0]+u.shift[1]*(p.a0-u.a0));add(p.shift[1],u.shift[1]);
            }
            q.diagAttach(old);
        }
#endif
    }
    void visit(const string& key,int depth){
        ++visited;
        string tag;
        int e=0,t=0;
        ifstream node(tree+"/"+key+".node");
        if(!(node>>tag)&&!fresh)abort();
        bool terminal=!fresh&&tag=="L";
        if(!fresh&&!terminal&&!(node>>e>>t))abort();
        q.region(box);q.prune();
        double score=0;
        if(!depth)score=stage(angSetting("ROOT",20),angSetting("ROOTSTEPS",120),5.e-6,7.e-7);
        else {
            int before=adjust&&depth%adjust==0?min(3,rounds):rounds;
            score=stage(before,steps,4.e-6,before==rounds?7.e-7:2.e-6);
            if(before<rounds&&score<goal){
                refresh(depth);score=stage(rounds-before,steps,3.e-6,6.e-7);
            }
        }
        if(!terminal&&score<goal&&score>=goal-angSetting("POLISH",.0022))
            score=stage(int(angSetting("EXTRA",5)),140,1.3e-6,3e-7);
        if(loud)cout<<key<<" score "<<score<<" old_terminal "<<terminal<<" cpu "<<cpu()-begin<<endl;
        // An empty grid or a diverged fit is no basis for broadcasting
        // 16 continuation seeds. Return the sentinel for a new fit.
        if (!(score >= -.8 && score <= 1.)) {
            ofstream(folder+"/"+key+".node")<<"L 100\n";
            return;
        }
        if((score>=goal&&(!fresh||depth||!angSetting("FORCE_SPLIT",0)))||(!fresh&&terminal)||depth>=maxDepth){
            record(key,score,score<goal);return;
        }
        if(fresh){
            // Greedy split through the largest surviving empirical spread.
            auto choices=q.spread(1.3e-6);
            bool ok=false;
            for(auto &c:choices){
                e=c.e;
                int a=lround(1000*box[e].a),b=lround(1000*box[e].b);
                if(b-a<50||c.sd<.0002)continue;
                t=clamp(int(round(100*c.mean))*10,(a+29)/10*10,(b-20)/10*10);
                ok=true;break;
            }
            if(!ok){record(key,score,true);return;}
        }
        ofstream(folder+"/"+key+".node")<<"S "<<e<<" "<<t<<'\n';
        Interval whole=box[e];
        auto saved=make_unique<Vec>(q.x);
        auto frame=make_unique<AngFrame>(q.angState);
#ifdef ANG_TRAIN
        double centers[F][9];
        for(int f=0;f<F;f++)copy_n(q.mobile[f].center,9,centers[f]);
        int epoch=q.angEpoch;
#endif
#ifdef DIAG
        auto geometry=make_unique<Fine::DiagState>(q.diagState);
#endif
        int windows[NE][2];memcpy(windows,q.window,sizeof windows);
        auto pick=make_unique<vector<Fine::Sample>[]>(F);
        for(int f=0;f<F;f++)pick[f]=q.sel[f];
        for(int i=0;i<2;i++){
            box[e]=whole;
            (i?box[e].a:box[e].b)=t*.001;
            if(i){
                if(adjust){
                    q.angActivate(*frame);
#ifdef ANG_TRAIN
                    for(int f=0;f<F;f++)copy_n(centers[f],9,q.mobile[f].center);
                    q.angEpoch=epoch;
#endif
#ifdef DIAG
                    q.diagAttach(*geometry);
#endif
                }
                q.x=*saved;
                for(int f=0;f<F;f++)q.sel[f].swap(pick[f]);
                memcpy(q.window,windows,sizeof windows);
            }
            visit(key+char('0'+i),depth+1);
            if(visited>int(angSetting("CAP",500)))exit(7);
        }
        box[e]=whole;
    }
    int run(string name,string tag){
        prefix=name;tree=name+".tree";folder=name+"."+tag;
        if(!filesystem::create_directories(folder))return 3;
        ifstream in(name+".domain");in>>word;
        for(auto& q:box){int a,b;in>>a>>b;q={.001*a,.001*b};}
        if(!in||!q.build(word,prefix+".ref"))return 4;
        Params p;
        if(!ifstream(prefix+".start",ios::binary).read((char*)&p,sizeof p))return 5;
        begin=cpu();
        q.region(box);q.load(p);
#ifdef N25_SAMPLES
        ifstream peaks(name+".peaks");
        int f;double y[3];
        while(peaks>>f>>y[0]>>y[1]>>y[2])if(0<=f&&f<F)q.push(f,y);
        q.prune();
#endif
        rescore(false);
        int init=angSetting("BASE",6);
        for(int i=0;i<init;i++){
            q.prox=i==0?.003:.0005;
            q.prox+=angSetting("BASEPROX",0)*pow(.75,i);
            double sig=angSetting("BASESIG",4.e-6);
            fit(sig*pow(1.6e-6/sig,i/max(1.,init-1.)),angSetting("BASESTEPS",100));
            rescore(i<init-1);
        }
        if(degree)q.angInit(angSetting("SIG",1.6e-6),angSetting("OBSERVE",35));
#ifdef DIAG
        if(diag)q.diagInit(diag,angSetting("SIG",1.6e-6),angSetting("RIDGE",.001),.09);
#endif
        visit("r",0);
        cout<<prefix<<" "<<tag<<" total "<<visited<<" leaves "<<leaves<<" new "<<inherited<<" fallback "<<misses
            <<" CPU "<<cpu()-begin<<" fit "<<effort<<" rescore "<<scan<<endl;
        return 0;
    }
};
int main(int argc,char** argv){
    if(argc!=3)return 2;
    return make_unique<Walk>()->run(argv[1],argv[2]);
}
