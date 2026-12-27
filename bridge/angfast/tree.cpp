// Build a baseline subtree with the original split heuristic. Keep each internal fit.
#define main standard_walker
#include "closing/search/walk.cpp"
#undef main
int visits=0, leaves=0;
void collect(const string& path, Estimate& s, int depth=0){
    visits++;save(path,s);
    if(s.score>=goal){
        ++leaves;node(path,"L");
        cout<<"leaf "<<path<<" "<<s.score<<" "<<(now()-start_ms)*.001<<endl;
        return;
    }
    if(late()||depth>32){cout<<"open "<<path<<" "<<s.score<<endl;exit(5);}
    auto cuts=candidates(s.p);if(cuts.empty())exit(6);
    auto c=choose(cuts,s);auto whole=box[c.e];
    auto part=make_unique<Estimate[]>(2);
    for(int j=0;j<2;j++){restrict_to(c,j,whole);part[j]=converge(s.p,false);}
    bool a=part[0].score>=goal,b=part[1].score>=goal;
    if(a!=b)slide(c,part.get(),b,whole);
    node(path,"S "+to_string(c.e)+" "+to_string(c.t));
    cout<<"split "<<path<<" "<<s.score<<" "<<c.e<<" "<<c.t<<" "<<(now()-start_ms)*.001<<endl;
    for(int j=0;j<2;j++){restrict_to(c,j,whole);collect(path+char('0'+j),part[j],depth+1);}
    box[c.e]=whole;
}
int main(int argc,char** argv){
    if(argc!=4)return 2;
    string prefix=argv[1],word;
    dir=argv[2];if(!filesystem::create_directories(dir))return 3;
    ifstream input(prefix+".domain");input>>word;
    for(auto& q:box){int a,b;input>>a>>b;q={.001*a,.001*b};}
    Q=make_unique<Fine>();
    if(!input||!Q->build(word,prefix+".ref"))return 3;
    auto s=make_unique<Estimate>();
    if(!ifstream(prefix+".start",ios::binary).read((char*)&s->p,sizeof(s->p)))return 4;
    goal=.00035;start_ms=now();limit_s=atof(argv[3]);
    *s=converge(s->p,false);
    collect("r",*s);
    cout<<"total "<<visits<<" leaves "<<leaves<<" CPU "<<(now()-start_ms)*.001<<endl;
}
