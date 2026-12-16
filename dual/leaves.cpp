#include <cstring>
#define STAR_LIBRARY
#include "star.cpp"
int main(int argc,char**argv){
 if(argc!=7)return 1;
 int h=atoi(argv[2]),start=atoi(argv[3]),stop=atoi(argv[4]),offset=atoi(argv[5]),den=atoi(argv[6]);valid.make(h);
 int id;string word;
 if(!(cin>>id>>word)||!py.G.parse(word))abort();
 ifstream f(argv[1],ios::binary);
 auto get=[&](){int i;if(!f.read((char*)&i,4))abort();return i;};
 while(f.peek()!=EOF){
    int row=get(),cnt=get();
    py.init(.4);py.reset();py.table=tables;py.nf=1;
    for(int k=0;k<cnt;k++){
      int e=get(),cut=get(),side=get();
      if(side==0)py.bounds[e].b=cut*.001;
      else py.bounds[e].a=cut*.001;
    }
    array<int,7226> data;
    if(!f.read((char*)data.data(),4*data.size()))abort();
    if(row<start||row>=stop||row%den!=offset)continue;
    array<double,7226> raw;
    for(int j=0;j<7226;j++)raw[j]=double(data[j])/(1<<26);
    Params p;static_assert(sizeof p==sizeof raw);memcpy(&p,raw.data(),sizeof p);
    py.loadparams(p);
    double t0=ms(),old=py.rescore(valid,-1,1);
    double b=old,c=old,d=old;long long vis=0;bool fair=old> -90;
    if(fair)for(int v=0;v<N;v++){
      Tables t;t.solve(valid,v);
      b+=(t.simple-t.inter)/3;c+=(t.simple-t.lag)/3;d+=(t.simple-t.best)/3;
      vis+=t.visits;
      if(t.visits>=50000||abs(t.best)>1e8)fair=false;
    }
    cout<<setprecision(10)<<row<<" "<<cnt<<" "<<old<<" "<<b-old<<" "<<c-old<<" "<<d-old<<" "<<d<<" "<<vis<<" "<<fair<<" "<<(ms()-t0)*.001<<endl;
 }
}
