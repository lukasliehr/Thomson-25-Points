#define main oldmain
#include "tree.cpp"
#undef main
int main(int argc,char**argv){
   if(argc!=9)return 2;
   string dir=argv[1];root=argv[2];int depth=atoi(argv[3]),steps=atoi(argv[4]);
   goal=atof(argv[5]);cap=atoi(argv[6]);
   string prefix=argv[7];
   medium.make(20);valid.make(10);
   int id=stoi(prefix),idx;string word;
   ifstream all(argv[8]);while(all>>idx>>word&&idx!=id){}
   if(!all||idx!=id||!py.G.parse(word))abort();
   py.init(.4);py.reset();py.grids();py.table=tables;py.nf=1;
   Estimate start;
   string name=prefix;
   name.pop_back();
   ifstream file(dir+"/"+name+".raw",ios::binary);
   if(!file.read((char*)&start.p,sizeof start.p))abort();
   name=prefix;
   while(name.back()!='_'){
      int side=name.back()-'0';name.pop_back();
      ifstream f(dir+"/"+name+".node");string sym;int e,t;
      if(!(f>>sym>>e>>t)||sym!="S")abort();
      if(side==0)py.bounds[e].b=min(py.bounds[e].b,.001*t);else py.bounds[e].a=max(py.bounds[e].a,.001*t);
   }
   py.loadparams(start.p);
   time0=ms();trials=0;start.score=py.rescore(valid,-1,1);
   bool pass=tree(prefix,start,depth,steps,1);
   cout<<"done "<<prefix<<" "<<pass<<" "<<trials<<" "<<(ms()-time0)*.001<<endl;
   return 0;
}
