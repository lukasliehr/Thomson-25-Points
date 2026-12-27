// Greedy hard descent of the original engine, no new price layers.
// All fitting and cut decisions call the unmodified discovery code directly.
#define main standard_walker
#include "closing/search/walk.cpp"
#undef main
int main(int argc,char** argv){
    if(argc!=5)return 2;
    string prefix=argv[1],out=argv[2],init=argv[3],word;
    ifstream input(prefix+".domain");input>>word;
    for(auto& q:box){int a,b;input>>a>>b;q={.001*a,.001*b};}
    Q=make_unique<Fine>();
    if(!input||!Q->build(word,prefix+".ref"))return 3;
    auto s=make_unique<Estimate>();
    if(!ifstream(init,ios::binary).read((char*)&s->p,sizeof(s->p)))return 4;
    goal=.00035;
    start_ms=now();
    *s=converge(s->p,false);
    for(int k=0;k<=atoi(argv[4]);k++){
        string base=out+"_d"+(k<10?"0":"")+to_string(k);
        ofstream dom(base+".domain");
        dom<<word<<"\n";
        for(auto& b:box)dom<<lround(1000*b.a)<<" "<<lround(1000*b.b)<<"\n";
        dom.close();
        filesystem::copy_file(prefix+".ref",base+".ref",filesystem::copy_options::overwrite_existing);
        ofstream(base+".start",ios::binary).write((char*)&s->p,sizeof s->p);
        cout<<base<<" score "<<setprecision(10)<<s->score<<" CPU "<<(now()-start_ms)*.001<<flush;
        if(s->score>=goal||k==atoi(argv[4])){cout<<endl;break;}
        auto cuts=candidates(s->p);
        if(cuts.empty()){cout<<" stuck"<<endl;break;}
        auto c=choose(cuts,*s);
        auto whole=box[c.e];
        auto part=make_unique<Estimate[]>(2);
        for(int j=0;j<2;j++){restrict_to(c,j,whole);part[j]=converge(s->p,false);}
        bool a=part[0].score>=goal,b=part[1].score>=goal;
        if(a!=b)slide(c,part.get(),b,whole);
        int keep=part[1].score<part[0].score;
        cout<<" edge "<<c.e<<" at "<<c.t<<" parts "<<part[0].score<<" "<<part[1].score<<" choose "<<keep<<endl;
        restrict_to(c,keep,whole);*s=part[keep];
    }
}
