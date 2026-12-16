#include "../consistency/fit.h"
#include <iomanip>
#include <map>
#include <chrono>
constexpr int KNOT=K;
constexpr int LM=15;
constexpr double slopes[LM]={0,.0001,-.0001,.0003,-.0003,.0009,-.0009,.0027,-.0027,.0081,-.0081,.0243,-.0243,.0729,-.0729};
using Val=array<double,LM>;
constexpr double neg=-1e30;
struct Tables {
 int n,d;
 vector<Val> K[8],tail[9];
 vector<int> spokes;
 vector<int> nodes;
 double simple=0,inter=0,lag=0,best=neg;
 long long visits=0;
 void add(Grid& g,int slot,int f,int j) {
    auto& fac=py.G.face[f];
    double q[3][150],m[3][150];
    for(int z=0;z<3;z++){
       int e=fac.e[z];
       auto &w=py.par.m[e]; auto &x=py.coef[e];
       for(int i=0;i<n;i++){
          double r=g.side[i];
          Sample y(r);double v=y.p[L];
          for(int l=0;l<L;l++)v+=x[l]*y.p[l];
          double t=r-.75, a=t*(w[3+KNOT]+t*w[4+KNOT]);
          double h=py.par.lam[fac.i[(z+1)%3]]+py.par.lam[fac.i[(z+2)%3]]+w[0]+5*w[1]*max(0.,r-.83)+5*w[2]*max(0.,r-1.);
          for(int k=0;k<KNOT;k++){
             double u=max(0.,1.-abs((r-.60)*20-k));
             a+=u*w[MC+k]; h+=u*w[3+k];
          }
          m[z][i]=h; q[z][i]=.5*v+fac.sign[z]*a;
          if(r<py.bounds[e].a-1e-8||r>py.bounds[e].b+1e-8)q[z][i]=-1e10;
       }
    }
    K[slot].resize(n*n);for(auto& u:K[slot])u.fill(neg);
    int s1=(j+2)%3,s2=(j+1)%3;double mx=neg;
    for(int i=0;i<(int)g.knots.size();i++){
       auto [a,b,c,cell]=g.map[i];auto [u,v,w]=g.angle[i];
       double t=q[0][a]+q[1][b]+q[2][c]+u*m[0][a]+v*m[1][b]+w*m[2][c];mx=max(mx,t);
       int h=g.map[i][s1]*n+g.map[i][s2];
       double dev=g.angle[i][s1]+g.angle[i][s2]-2*M_PI/d;
       auto& r=K[slot][h];
       for(int l=0;l<LM;l++)r[l]=max(r[l],t+slopes[l]*dev);
    }
    simple+=mx;
 }
 void dfs(int first,int a,int j,const Val& prefix) {
   visits++;
   if(visits>50000)return;
   if(j==d-1){
     auto& r=K[j][a*n+first];double y=1e30;
     for(int l=0;l<LM;l++)y=min(y,prefix[l]+r[l]);
     if(y>best){best=y;spokes=nodes;}
     return;
   }
   pair<double,int> list[150];int cnt=0;
   for(int b=0;b<n;b++){
      auto& r=K[j][a*n+b];auto& u=tail[j+1][first*n+b];double z=1e30;
      for(int l=0;l<LM;l++)z=min(z,prefix[l]+r[l]+u[l]);
      if(z>best+1.e-13)list[cnt++]={z,b};
   }
   sort(list,list+cnt,greater<>());
   for(int h=0;h<cnt;h++) {
     auto [z,b]=list[h];if(z<=best+1e-13)break;
     Val next;
     auto& r=K[j][a*n+b];for(int l=0;l<LM;l++)next[l]=prefix[l]+r[l];
     nodes[j+1]=b;dfs(first,b,j+1,next);
   }
 }
 void solve(Grid& g,int v) {
    n=g.side.size();d=py.G.degree[v];
    vector<int> adj; int u=0;
    for(char c:py.G.word){if(c==',')u++;else if(u==v)adj.push_back(c-'a');}
    vector<int> root(25,-1);
    for(int f=0;f<F;f++)for(int j=0;j<3;j++)if(py.G.face[f].i[j]==v)root[py.G.face[f].i[(j+1)%3]]=3*f+j;
    for(int j=0;j<d;j++){auto h=root[adj[j]];if(h<0)abort();add(g,j,h/3,h%3);}
    for(int j=d-1;j>=0;j--){
       tail[j].resize(n*n);
       for(int c=0;c<n;c++)for(int a=0;a<n;a++){
          auto& r=tail[j][c*n+a];
          if(j==d-1){r=K[j][a*n+c];continue;}
          r.fill(neg);
          for(int b=0;b<n;b++){
             auto& k=K[j][a*n+b];auto& z=tail[j+1][c*n+b];
             for(int l=0;l<LM;l++)r[l]=max(r[l],k[l]+z[l]);
          }
       }
    }
    Val acc;acc.fill(neg);pair<double,int> todo[150];
    for(int a=0;a<n;a++){
       auto& z=tail[0][a*n+a];
       for(int l=0;l<LM;l++)acc[l]=max(acc[l],z[l]);
       todo[a]={*min_element(z.begin(),z.end()),a};
    }
    lag=*min_element(acc.begin(),acc.end());inter=acc[0];
    sort(todo,todo+n,greater<>());
    nodes.resize(d);
    for(int j=0;j<n;j++){
       if(todo[j].first<=best+1e-13)break;
       nodes[0]=todo[j].second;
       dfs(nodes[0],nodes[0],0,Val{});
    }
 }
};
#ifndef STAR_LIBRARY
int main(int argc,char**argv){
 if(argc<3)return 1;
 int h=atoi(argv[2]);valid.make(h);
 int id;string word;
 while(cin>>id>>word){
   if(!py.G.parse(word))abort();
   py.init(.4);py.reset();py.grids();py.table=tables;py.nf=1;
   Params p;
   ifstream f(string(argv[1])+"/"+to_string(id),ios::binary);
   if(!f.read((char*)&p,sizeof p))continue;
   py.loadparams(p);
   double t0=ms(),old=py.rescore(valid,-1,1);
   double b=old,c=old,d=old;long long vis=0;
   for(int v=0;v<N;v++){
      Tables t;t.solve(valid,v);
      b+=(t.simple-t.inter)/3;c+=(t.simple-t.lag)/3;d+=(t.simple-t.best)/3;
      vis+=t.visits;
      if(argc>3)cout<<"v "<<v<<" "<<(t.simple-t.inter)<<" "<<(t.simple-t.best)<<" "<<t.visits<<endl;
   }
   cout<<setprecision(9)<<id<<" "<<old<<" "<<b<<" "<<c<<" "<<d<<" "<<d-old<<" "<<vis<<" "<<(ms()-t0)*.001<<endl;
 }
}
#endif
