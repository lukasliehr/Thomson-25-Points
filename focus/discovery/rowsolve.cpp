#define LIBRUN
#include "search.cpp"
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
        double t0=ms();
        double v=fitjob(p,rounds,steps,byrow?.000007:.000020,.03,false);
        cout<<id<<" "<<mask<<" "<<v<<" "<<(ms()-t0)/1000<<endl;
        ofstream save(out+"/"+tag,ios::binary);save.write((const char*)&p,sizeof p);
    }
}
