// Optional search only. Continue at any leaf in an existing, labelled tree.
#define main initial_program
#include "../enclosure/grow.cpp"
#undef main
int main(int argc,char**argv){
    if(argc!=9)return 2;
    string dir=argv[1];root=argv[2];int depth=atoi(argv[3]),steps=atoi(argv[4]);
    goal=atof(argv[5]);cap=atoi(argv[6]);
    string word=argv[7],name=argv[8];
    prepare();setup(word);constraints(dir,name);py.grids();
    Estimate start;start.p=load(dir+"/"+name+".raw");
    py.loadparams(start.p);
    time0=ms();trials=0;start.score=py.rescore(valid,-1,1);
    if(start.score<goal)start=maximize(start.p,8,steps,.000004);
    bool pass=tree(name,start,depth,steps);
    cout<<"done "<<name<<" "<<pass<<" "<<trials<<" "<<(ms()-time0)*.001<<endl;
    return pass?0:1;
}
