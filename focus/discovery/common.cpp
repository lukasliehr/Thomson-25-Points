#define LIBRUN
#include "search.cpp"
int main(int argc,char**argv){
    if(argc!=6)return 2;
    string seeds=argv[1],out=argv[2];
    int rounds=atoi(argv[3]),steps=atoi(argv[4]);
    double b=atof(argv[5]);penalty=b;
    double H[25][25];ifstream in("hmat");
    for(auto &row:H)for(auto &h:row)in>>h;
    if(!in)abort();
    filesystem::create_directories(out);
    prepare();
    int id;string word,perm;
    while(cin>>id>>word>>perm){
        setup(word);
        offset=22*b;
        for(int e=0;e<300;e++){
           auto ij=e<69?py.G.edge[e]:py.G.other[e-69];
           lin[e]=-2*b*H[perm[ij.i]-97][perm[ij.j]-97];
           quad[e]=0;
        }
        auto p=load(seeds+"/"+to_string(id));
        double t0=ms();
        double v=fitjob(p,rounds,steps,.000009,.03,false);
        cout<<id<<" "<<v<<" "<<(ms()-t0)/1000<<endl;
        ofstream save(out+"/"+to_string(id),ios::binary);save.write((const char*)&p,sizeof p);
    }
}
