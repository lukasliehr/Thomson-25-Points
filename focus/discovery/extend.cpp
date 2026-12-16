#define main first_tree_search
#include "tree.cpp"
#undef main
void readtree(string dir, NodeState &v,priority_queue<NodeState>&q){
    string state; ifstream f(dir+"/"+v.path+".node");
    if(!(f>>state))abort();
    if(state=="L"){
        if(!(f>>v.g))abort();
        v.p=load(dir+"/"+v.path+".raw");
        q.push(v);return;
    }
    int e,t;if(state!="S"||!(f>>e>>t))abort();
    auto old=v.B[e];string name=v.path;
    v.path=name+"0";v.B[e].b=t*.001;readtree(dir,v,q);
    v.B[e]=old;
    v.path=name+"1";v.B[e].a=t*.001;readtree(dir,v,q);
    v.B[e]=old;v.path=name;
}
int main(int argc,char**argv){
    if(argc<8)return 1;
    int id=atoi(argv[1]);setupcase(id);prepare();init_cost(id,atof(argv[2]));
    string dir=argv[3];int count=atoi(argv[4]),k=atoi(argv[5]),steps=atoi(argv[6]),rounds=atoi(argv[7]);
    NodeState v;v.path="z";copy_n(py.bounds,300,v.B.begin());
    priority_queue<NodeState> queue;readtree(dir,v,queue);
    cout<<"resuming "<<queue.size()<<" "<<queue.top().g<<endl;
    for(int step=0;step<count;step++){
        NodeState parent=queue.top();queue.pop();
        double v0=parent.g;
        if(parent.path.size()<34){
           optimize(parent,6,130,.000003);
           save(dir,parent);
           if(parent.g<queue.top().g-.012){
               cout<<"refined "<<parent.path<<" "<<v0<<" -> "<<parent.g<<endl;
               queue.push(parent);continue;
           }
        }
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
            double key=max(x,y)+.08*max(min(x,y),parent.g-.050);
            if(key<best){best=key;opt=c;copy_n(kids,2,pair);}
            if(max(x,y)<parent.g-.010)break;
        }
        if(best>1e5){cout<<"No proposals "<<parent.path<<endl;break;}
        ofstream(dir+"/"+parent.path+".node")<<"S "<<opt.e<<" "<<opt.bound<<" "<<setprecision(12)<<parent.g<<endl;
        for(int s=0;s<2;s++){save(dir,pair[s]);queue.push(pair[s]);}
        cout<<step<<" "<<parent.path<<" "<<v0<<" -> "<<parent.g<<" "<<opt.e<<" "<<opt.bound<<" "<<pair[0].g<<" "<<pair[1].g<<" max "<<queue.top().g<<" time "<<ms()/1000<<endl;
    }
}
