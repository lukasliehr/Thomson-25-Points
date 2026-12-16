#define LIBRUN
#include "search.cpp"
#include <queue>
struct Cut {int e,bound;double merit;};
#include "../enclosure/alternatives.h"
struct NodeState {
    string path;
    double g;
    Params p;
    array<Interval,300> B;
    bool operator<(const NodeState& z) const{return g<z.g;}
};
inline void save(string dir,const NodeState& v){
    ofstream s(dir+"/"+v.path+".raw",ios::binary);
    s.write((const char*)&v.p,sizeof v.p);
    ofstream t(dir+"/"+v.path+".node");
    t<<"L "<<setprecision(12)<<v.g<<endl;
}
vector<Cut> options(const NodeState& v){
    copy(v.B.begin(),v.B.end(),py.bounds);
    py.loadparams(v.p);Solver::Peaks peaks;
    py.rescore(valid,-1,1,&peaks);
    vector<Cut> cuts;
    for(int e=0;e<69;e++){
        auto [l,h]=py.bounds[e];if(h-l<.27)continue;
        double a=peaks.best[e][0],b=peaks.best[e][1];
        int t=10*int(round(50*(a+b)));
        if(abs(a-b)>.03&&t>1000*l+50&&t<1000*h-50)
            cuts.push_back({e,t,abs(a-b)+.02*min(1.,(t-750.)/130)});
    }
    sort(cuts.begin(),cuts.end(),[](auto a,auto b){return a.merit>b.merit;});
    return extras(cuts);
}
void optimize(NodeState &v,int rounds,int steps,double sig=.000007){
    copy(v.B.begin(),v.B.end(),py.bounds);
    v.g=fitjob(v.p,rounds,steps,sig,.044,false);
}
#ifndef ROW_BRANCH
int main(int argc,char**argv){
    if(argc<9)return 1;
    int id=atoi(argv[1]);setupcase(id);prepare();init_cost(id,atof(argv[2]));
    string dir=argv[4];filesystem::create_directories(dir);
    int nodes=atoi(argv[5]), k=atoi(argv[6]),steps=atoi(argv[7]),rounds=atoi(argv[8]);
    NodeState v;v.path="z";copy_n(py.bounds,300,v.B.begin());v.p=load(argv[3]);
    for(int j=9;j+2<argc;j+=3){int e=atoi(argv[j]);v.B[e]={.001*atoi(argv[j+1]),.001*atoi(argv[j+2])};}
    optimize(v,8,180);save(dir,v);
    priority_queue<NodeState> queue; queue.push(v);
    for(int step=0;step<nodes;step++){
        NodeState parent=queue.top();queue.pop();
        auto cuts=options(parent);
        double best=1e6;
        NodeState pair[2];Cut opt{};
        for(int j=0;j<min((int)cuts.size(),k);j++){
            auto c=cuts[j]; auto &b=parent.B[c.e];
            int t=c.bound;
            if(t<1000*b.a+35||t>1000*b.b-35)continue;
            NodeState kids[2]={parent,parent};
            kids[0].B[c.e].b=t*.001;kids[1].B[c.e].a=t*.001;
            for(int s=0;s<2;s++){kids[s].path+=char('0'+s);optimize(kids[s],rounds,steps);}
            double x=kids[0].g,y=kids[1].g;
            if(step==0)cout<<"trial "<<c.e<<" "<<t<<" "<<x<<" "<<y<<endl;
            double key=max(x,y)+.12*max(min(x,y),parent.g-.07);
            if(key<best){best=key;opt=c;copy_n(kids,2,pair);}
        }
        if(best>1e5){cout<<"No proposals "<<parent.path<<endl;break;}
        ofstream(dir+"/"+parent.path+".node")<<"S "<<opt.e<<" "<<opt.bound<<" "<<setprecision(12)<<parent.g<<endl;
        for(int s=0;s<2;s++){save(dir,pair[s]);queue.push(pair[s]);}
        cout<<step<<" "<<parent.path<<" "<<parent.g<<" "<<opt.e<<" "<<opt.bound<<" "<<pair[0].g<<" "<<pair[1].g<<" max "<<queue.top().g<<" time "<<ms()/1000<<endl;
    }
}
#endif
