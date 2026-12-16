#define RESEARCH_DRIVER
#include "solve.cpp"
#include <iomanip>
static void prepare() {
    coarse.make(30);medium.make(15);valid.make(10);
}
static double polish(const Vec &v,int it){
    py.x=v;py.grids();py.table=tables;py.nf=1;py.evals=0;
    for(int j=0;j<7;j++){
        Grid &t=(j<2?coarse:(j<5?medium:valid));
        int slot=std::min(j,5);
        if(j>=6)for(int f=0;f<F;f++)for(int k=0;k<FT;k++)for(int i=0;i<80;i++)tables[f].v[k][i]=tables[f].v[k][i+16];
        if(py.rescore(t,16*slot,16)<-90)return -100;
        py.fit(.000006*pow(.5,j),it);
    }
    return py.rescore(valid,-1,1);
}
int main(int argc,char**argv){
   if(argc!=4&&argc!=5)return 1;
   string dir=argv[1],out=argv[2];int it=atoi(argv[3]);
   prepare();
   int target;
   while(cin>>target){
       ifstream all(argc==5?argv[4]:"graphs/fullerenes.txt");int id;string word;
       while(all>>id>>word&&id!=target);
       if(!all||id!=target||!py.G.parse(word))abort();
       py.init(.4);py.reset();py.grids();py.table=tables;py.nf=1;
       Params p;
       ifstream ff(dir+"/"+to_string(id),ios::binary);
       if(!ff.read((char*)&p,sizeof p))abort();
       py.loadparams(p);
       int k;cin>>k;
       string name=to_string(id);
       for(int a=0;a<k;a++){
           int i,l,h;
           if(!(cin>>i>>l>>h)||i<0||i>=300||l<580||l>=h||h>2000)abort();
           py.bounds[i].a=max(py.bounds[i].a,l*.001);
           py.bounds[i].b=min(py.bounds[i].b,h*.001);
           name+="_"+to_string(i)+"_"+to_string(l)+"_"+to_string(h);
       }
       double b=ms();
       Solver::Peaks peaks;
       double val=py.rescore(valid,-1,1,&peaks);
       auto start=py.x;
       double lower=polish(start,it);
       double end=ms();
       ofstream output(out+"/"+name,ios::binary);
       output.write((const char*)&py.par,sizeof py.par);output.close();
       py.rescore(valid,-1,1,&peaks);
       vector<pair<double,int>> scores;
       for(int i=0;i<E;i++)scores.emplace_back(abs(peaks.best[i][0]-peaks.best[i][1]),i);
       sort(scores.rbegin(),scores.rend());
       cout<<name<<" "<<setprecision(9)<<val<<" "<<lower<<" "<<int(end-b)<<"ms";
       for(int j=0;j<6;j++){
           int t=scores[j].second;
           cout<<" "<<t<<"/"<<int(500*(peaks.best[t][0]+peaks.best[t][1]));
       }
       cout<<endl;
   }
}
