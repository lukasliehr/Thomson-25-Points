#define ROW_BRANCH
#include "tree.cpp"

int main(int argc,char**argv){
    if(argc!=8)return 2;
    string seeds=argv[1],out=argv[2];
    int rounds=atoi(argv[3]),steps=atoi(argv[4]);
    double b=atof(argv[5]);penalty=b;
    int byrow=atoi(argv[6]);double rho=atof(argv[7]);
    double H[25][25];ifstream in("hmat");
    for(auto &row:H)for(auto &h:row)in>>h;
    if(!in)abort();
    filesystem::create_directories(out);
    prepare();
    int id,mask;string word,perm;
    while(cin>>id>>word>>perm>>mask){
        setup(word);
        double Q[25][25];
        for(int i=0;i<25;i++)for(int j=0;j<25;j++)Q[i][j]=(i==j)-H[perm[i]-97][perm[j]-97];
        offset=22*b*rho;
        for(int i=0;i<25;i++)if(mask>>i&1)offset+=b*Q[i][i];
        for(int e=0;e<300;e++){
           auto ij=e<69?py.G.edge[e]:py.G.other[e-69];
           double w=rho*Q[ij.i][ij.j];
           for(int i=0;i<25;i++)if(mask>>i&1) w+=Q[i][ij.i]*Q[i][ij.j];
           lin[e]=2*b*w;quad[e]=0;
        }
        auto tag=to_string(id)+"_"+to_string(mask);
        auto p=load(seeds+"/"+(byrow?tag:to_string(id)));

        NodeState v;v.path="z";copy_n(py.bounds,300,v.B.begin());v.p=p;
        double t0=ms();
        string dir=out+"/"+tag;filesystem::create_directories(dir);
        optimize(v,22,steps,.0000035);save(dir,v);
        cout<<tag<<" root "<<v.g<<endl;
        int nodes=rounds,k=4;
        double goal=.3015;
        priority_queue<NodeState> queue; queue.push(v);
        for(int step=0;step<nodes && queue.top().g>goal;step++){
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
                for(int s=0;s<2;s++){kids[s].path+=char('0'+s);optimize(kids[s],7,100);}
                double x=kids[0].g,y=kids[1].g;
                double key=max(x,y)+.12*max(min(x,y),parent.g-.07);
                if(key<best){best=key;opt=c;copy_n(kids,2,pair);}
            }
            if(best>1e5){cout<<"No proposals "<<parent.path<<endl;break;}
            ofstream(dir+"/"+parent.path+".node")<<"S "<<opt.e<<" "<<opt.bound<<" "<<setprecision(12)<<parent.g<<endl;
            for(int s=0;s<2;s++){save(dir,pair[s]);queue.push(pair[s]);}
            cout<<step<<" "<<parent.path<<" "<<parent.g<<" "<<opt.e<<" "<<opt.bound<<" "<<pair[0].g<<" "<<pair[1].g<<" max "<<queue.top().g<<" time "<<ms()/1000<<endl;
        }

        cout<<"result "<<tag<<" "<<queue.top().g<<" "<<(ms()-t0)/1000<<endl;
    }
}
