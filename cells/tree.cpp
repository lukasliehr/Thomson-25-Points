/* Numerical tree search. The proof uses only replay.cpp and its headers. */
#define RESEARCH_DRIVER
#include "solve.cpp"
#include <iomanip>
#include <filesystem>
static int target,limit,depth_limit,steps,visits=0;
static string dir;
static ofstream out;
static double evaluate(const Vec&start,int n,int its,double threshold){
    py.x=start;py.grids();py.table=tables;py.nf=1;py.evals=0;
    for(int j=0;j<its;j++){
        Grid &t=(j==0?coarse:medium);
        if(py.rescore(t,16*j,16)<-90)return -100;
        py.fit(.000005*pow(.42,j),n);
    }
    double v=py.rescore(medium,-1,1);
    if(v<threshold)return v;
    for(int j=its;j<6;j++){
        if(py.rescore(j==its?medium:valid,16*j,16)<-90)return -100;
        py.fit(.0000003*pow(.45,j-its),2*n);
    }
    return py.rescore(valid,-1,1);
}
static bool search(const Vec& start,int depth,string prefix,int phase=0){
    if(visits>=limit)return false;
    ++visits;
    double begin=ms();
    auto s=evaluate(start,steps,4,.00145);
    Solver::Peaks peaks;
    auto med=py.rescore(medium,-1,1,&peaks);
    bool terminal=s>.00155 && med>.00145;
    string name=dir+"/"+(prefix.empty()?"root":prefix);
    ofstream data(name,ios::binary);
    data.write((const char*)&py.par,sizeof py.par);data.close();
    cout<<visits<<" "<<(prefix.empty()?"root":prefix)<<" "<<setprecision(9)<<s<<" "<<med<<" "<<(ms()-begin)<<" ms ";
    if(terminal){
        int eps=std::max(3,std::min(500,int((s-.0009)*12500)));
        out<<"L "<<eps<<" "<<prefix<<"\n";out.flush();
        cout<<"leaf "<<eps<<endl;
        return true;
    }
    vector<pair<double,int>> scores;
    for(int i=0;i<E;i++)if(py.bounds[i].b-py.bounds[i].a>.19){
        double x=peaks.best[i][0],y=peaks.best[i][1];
        scores.emplace_back(abs(x-y)+.3*(py.bounds[i].b-py.bounds[i].a),i);
    }
    sort(scores.rbegin(),scores.rend());
    if(scores.empty()||depth>=depth_limit){
        out<<"? "<<prefix<<"\n";out.flush();cout<<"stop"<<endl;return false;
    }
    int e=scores[0].second;
    Interval original=py.bounds[e];
    int l=round(1000*original.a),h=round(1000*original.b);
    int cut=int(round((.5*(peaks.best[e][0]+peaks.best[e][1])-.59)/.02))*20+590;
    if(cut<l+40||cut>h-40)cut=(((l+h)/2)/20)*20+10;
    auto seed=py.x;
    out<<"S "<<e<<" "<<cut<<"\n";out.flush();cout<<"split "<<e<<" "<<cut<<endl;
    py.bounds[e].b=cut*.001;
    bool ok=search(seed,depth+1,prefix+'0');
    py.bounds[e].a=cut*.001;py.bounds[e].b=original.b;
    ok=search(seed,depth+1,prefix+'1')&&ok;
    py.bounds[e]=original;
    return ok;
}
int main(int argc,char**argv){
   if(argc!=7&&argc!=8)return 1;
   target=atoi(argv[1]);dir=argv[3];limit=atoi(argv[4]);depth_limit=atoi(argv[5]);steps=atoi(argv[6]);
   std::filesystem::create_directories(dir);
   ifstream all(argc==8?argv[7]:"graphs/fullerenes.txt");int id;string word;
   while(all>>id>>word&&id!=target);
   if(!all||id!=target||!py.G.parse(word))abort();
   py.init(.4);py.reset();py.grids();py.table=tables;py.nf=1;
   Params p;
   ifstream ff(string(argv[2])+"/"+to_string(id),ios::binary);
   if(!ff.read((char*)&p,sizeof p))abort();
   py.loadparams(p);
   coarse.make(50);medium.make(20);valid.make(10);
   out.open(dir+"/shape");
   auto v=py.x;
   if(!search(v,0,"")){cerr<<"unresolved"<<endl;return 2;}
   return 0;
}
