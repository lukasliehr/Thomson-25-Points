#include "active.h"
#include <iomanip>
#include <map>
#include <chrono>
constexpr int KNOT=K;
constexpr int LM=15, MAXKEEP=8, MAXBUF=80;
struct Extra{int i,j,id;double w;int top[MAXBUF];};
double pfx[231][256],trace[231][96],blend[231][96],der[231][96];
int pairid[25][25],mult[231];
vector<Extra> extra[25];
static void setup(){
  int A[25][25]={};
  for(int e=0;e<69;e++){auto p=py.G.edge[e];A[p.i][p.j]=A[p.j][p.i]=1;}
  fill_n(mult,231,0);
  for(int e=0;e<231;e++){
    auto p=py.G.other[e];pairid[p.i][p.j]=pairid[p.j][p.i]=e;
    for(int k=0;k<25;k++)mult[e]+=A[p.i][k]*A[p.j][k];
  }
  for(int v=0;v<25;v++){
    extra[v].clear();vector<int> adj;int u=0;
    for(char c:py.G.word){if(c==',')u++;else if(u==v)adj.push_back(c-'a');}
    int d=adj.size();
    for(int i=1;i<d;i++)for(int j=0;j<i;j++)if(!A[adj[i]][adj[j]]){
       int e=pairid[adj[i]][adj[j]];
       extra[v].push_back({i,j,e,1./mult[e]});
    }
  }
}
static void maxima(){
  for(int e=0;e<231;e++)if(mult[e]) {
     auto [lo,hi]=py.bounds[e+69];double peak=-1e30;
     for(int j=0;j<256;j++){
       double r=lo+(hi-lo)*j/255.;Sample a(r);
       double t=a.p[L];for(int l=0;l<L;l++)t+=a.p[l]*py.coef[69+e][l];
       pfx[e][j]=peak=max(t,peak);
     }
  }
}
inline int highest(double a,double b,int e,int n){
   double d=a*sqrt(1-.25*b*b)+b*sqrt(1-.25*a*a);
   auto [lo,hi]=py.bounds[69+e];
   return clamp(int(ceil((d-lo)/(hi-lo)*(n-1))),0,n-1);
}
struct Center {
 int f[8],d,n;
 alignas(64) double feat[8][FT][MAXBUF];
} storage[N];
constexpr double slopes[LM]={0,.0001,-.0001,.0003,-.0003,.0009,-.0009,.0027,-.0027,.0081,-.0081,.0243,-.0243,.0729,-.0729};
using Val=array<double,LM>;
constexpr double neg=-1e30;
struct Tables {
 int n,d,v0,keep;
 int anchor[8],corner[8],ns=0;
 Grid* grid;
 struct Rim {double price,gap;int idx;};
 struct Record { double score,ratio;int key;int a[8],b[8],seq[8]; };
 vector<Rim> choices[8];
 Record chosen[MAXKEEP];
 vector<int> maxidx[8];
 void update() {
   // Index candidate by coarse spoke-length pattern, with exact mixture over rim choices.
   int key=0;for(int x:nodes)key=7*key+clamp(int(10*grid->side[x]-5.3),0,6);
   struct Line { double a,b;int idx[8];};
   auto eval=[&](double slope){
      Line u{};
      for(int j=0;j<d;j++){
         int h=nodes[j]*n+nodes[(j+1)%d];
         auto& A=choices[j];int start=maxidx[j][h],len=maxidx[j][h+1]-start;
         if(len<=0)abort();
         const Rim *p=&A[start];
         int best=0;double mx=neg;
         for(int k=0;k<len;k++) {
            double q=p[k].price+slope*p[k].gap;
            if(q>mx){mx=q;best=k;}
         }
         u.a+=p[best].price;u.b+=p[best].gap;u.idx[j]=p[best].idx;
      }
      return u;
   };
   Line low=eval(-1000),high=eval(1000);
   if(low.b>1e-10||high.b< -1e-10)return;
   for(int it=0;it<25;it++){
      if(high.b-low.b<1e-12)break;
      double l=(low.a-high.a)/(high.b-low.b);
      auto z=eval(l);
      if(z.a+l*z.b<=low.a+l*low.b+1e-12)break;
      if(z.b<0)low=z;else high=z;
   }
   double p=high.b-low.b<1.e-12?.5:high.b/(high.b-low.b);
   double val=p*low.a+(1-p)*high.a;
   for(auto &c:extra[v0]){
      int k=highest(grid->side[nodes[c.i]],grid->side[nodes[c.j]],c.id,256);
      val+=3*c.w*(pfx[c.id][k]-pfx[c.id][255]);
   }
   if(val<=best+1.e-13)return;
   int ind=0;while(ind<ns && chosen[ind].key!=key)ind++;
   if(ind<ns && val<=chosen[ind].score)return;
   if(ind==ns && ind==keep)ind--;
   Record q{val,p,key};for(int j=0;j<d;j++){q.a[j]=low.idx[j];q.b[j]=high.idx[j];q.seq[j]=nodes[j];}
   chosen[ind]=q;
   ns=min(keep,max(ns,ind+1));
   for(int h=ind;h>0 && chosen[h].score>chosen[h-1].score;h--)swap(chosen[h],chosen[h-1]);
   if(ns==keep)best=chosen[keep-1].score;
 }
 void install(int slot) {
    auto& M=storage[v0];M.n=slot+keep;M.d=d;
    if(!ns||M.n>MAXBUF)abort();
    for(auto &c:extra[v0])for(int j=0;j<keep;j++){
       auto& r=chosen[j%ns];
       c.top[slot+j]=highest(grid->side[r.seq[c.i]],grid->side[r.seq[c.j]],c.id,96);
    }
    for(int j=0;j<d;j++){
       M.f[j]=anchor[j];
       for(int k=0;k<keep;k++){
          auto& q=chosen[k%ns];auto a=grid->knots[q.a[j]];auto b=grid->knots[q.b[j]];
          Node u(a[0],a[1],a[2]), v(b[0],b[1],b[2]);
          for(int z=0;z<FT;z++){
            double mult=(z<FB || z==FT-1)?1.:((z-FB)/PD==corner[j]?2.:-1.);
            M.feat[j][z][slot+k]=mult*(u.w[z]*q.ratio+v.w[z]*(1-q.ratio))/3;
          }
       }
    }
 }

 vector<Val> K[8],tail[9];
 vector<vector<double>> pairPenalty;
 void reparam() {
    struct Arc {int i,j;vector<double>b,di,dj;};
    vector<Arc> A;
    auto init=[&](int i,int j){A.emplace_back();auto& a=A.back();a.i=i;a.j=j;a.b.resize(n*n);a.di.resize(n);a.dj.resize(n);};
    for(int j=0;j<d;j++){init(j,(j+1)%d);for(int k=0;k<n*n;k++)A.back().b[k]=K[j][k][0];}
    for(auto& c:extra[v0]){
       init(c.i,c.j);auto& a=A.back();
       for(int i=0;i<n;i++)for(int j=0;j<n;j++){
           int k=highest(grid->side[i],grid->side[j],c.id,256);
           a.b[i*n+j]=3*c.w*(pfx[c.id][k]-pfx[c.id][255]);
       }
    }
    for(int step=0;step<12;step++)for(int j=0;j<d;j++){
       double mm[32][150],av[150]={};
       for(int t=0;t<(int)A.size();t++){
         auto& a=A[t];if(a.i!=j&&a.j!=j)continue;
         double *x=mm[t];fill_n(x,n,neg);
         if(a.i==j)for(int r=0;r<n;r++){
           double mx=neg;for(int u=0;u<n;u++)mx=max(mx,a.b[r*n+u]+a.dj[u]);x[r]=max(-30.,a.di[r]+mx);
         }else{
           for(int r=0;r<n;r++)for(int u=0;u<n;u++)x[u]=max(x[u],a.b[r*n+u]+a.di[r]);
           for(int r=0;r<n;r++)x[r]=max(-30.,a.dj[r]+x[r]);
         }
         for(int r=0;r<n;r++)av[r]+=x[r]/(d-1);
       }
       for(int t=0;t<(int)A.size();t++){
         auto& a=A[t];if(a.i!=j&&a.j!=j)continue;
         auto& z=a.i==j?a.di:a.dj;for(int r=0;r<n;r++)z[r]+=av[r]-mm[t][r];
       }
    }
    double global=0;
    for(int t=d;t<(int)A.size();t++){
       auto& a=A[t];
       double mx=neg;
       for(int i=0;i<n;i++)for(int j=0;j<n;j++){
          double& h=a.b[i*n+j];h+=a.di[i]+a.dj[j];mx=max(mx,h);
       }
       for(double& h:a.b)h-=mx;
       global+=mx;
       pairPenalty.push_back(move(a.b));
    }
    for(int t=0;t<d;t++){
       for(int i=0;i<n;i++)for(int j=0;j<n;j++){
          double z=A[t].di[i]+A[t].dj[j]+global/d;
          for(auto& v:K[t][i*n+j])v+=z;
       }
    }
 }

 vector<int> spokes;
 vector<int> nodes;
 double simple=0,inter=0,lag=0,best=neg;
 long long visits=0;
 void add(Grid& g,int slot,int f,int j) {
    anchor[slot]=f;corner[slot]=j; auto& fac=py.G.face[f];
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
    vector<int> sizes(n*n,0);
    int nn=g.knots.size();
    for(int i=0;i<nn;i++)sizes[g.map[i][s1]*n+g.map[i][s2]]++;
    maxidx[slot].resize(n*n+1);int cnt=0;
    for(int i=0;i<n*n;i++){maxidx[slot][i]=cnt;cnt+=sizes[i];}
    maxidx[slot][n*n]=cnt;
    choices[slot].resize(nn);
    for(int i=0;i<(int)g.knots.size();i++){
       auto [a,b,c,cell]=g.map[i];auto [u,v,w]=g.angle[i];
       double t=q[0][a]+q[1][b]+q[2][c]+u*m[0][a]+v*m[1][b]+w*m[2][c];mx=max(mx,t);
       for(int z=0;z<3;z++){
           double r[PD];role(r,g.knots[i][z],g.angle[i][z]);
           double y=0;
           for(int h=0;h<PD;h++)y+=r[h]*py.par.weights[fac.e[z]][h];
           t+=z==j?2*y:-y;
       }
       int h=g.map[i][s1]*n+g.map[i][s2];
       double dev=g.angle[i][s1]+g.angle[i][s2]-2*M_PI/d;
       choices[slot][maxidx[slot][h]+(--sizes[h])]=Rim{t,dev,i};
       auto& r=K[slot][h];
       for(int l=0;l<LM;l++)r[l]=max(r[l],t+slopes[l]*dev);
    }
    simple+=mx;
 }
 void dfs(int first,int a,int j,const Val& prefix) {
   visits++;
   if(visits>(keep>1?15000:20000000)){if(keep==1)abort();return;}
   if(j==d-1){
     auto& r=K[j][a*n+first];double y=1e30;
     for(int l=0;l<LM;l++)y=min(y,prefix[l]+r[l]);
     if(y>best+1.e-13)update();
     return;
   }
   pair<double,int> list[150];int cnt=0;
   for(int b=0;b<n;b++){
      auto& r=K[j][a*n+b];auto& u=tail[j+1][first*n+b];double z=1e30;
      for(int l=0;l<LM;l++)z=min(z,prefix[l]+r[l]+u[l]);
      if(z>best+1.e-13){
         double pen=0;
         for(auto& c:extra[v0])if(c.i==j+1){
            pen+=pairPenalty[&c-extra[v0].data()][b*n+nodes[c.j]];
         }
         z+=pen;
         if(z>best+1e-13)list[cnt++]={z,b};
      }
   }
   sort(list,list+cnt,greater<>());
   for(int h=0;h<cnt;h++) {
     auto [z,b]=list[h];if(z<=best+1e-13)break;
     Val next;
     auto& r=K[j][a*n+b];for(int l=0;l<LM;l++)next[l]=prefix[l]+r[l];
     for(auto& c:extra[v0])if(c.i==j+1){
        double pen=pairPenalty[&c-extra[v0].data()][b*n+nodes[c.j]];
        for(int l=0;l<LM;l++)next[l]+=pen;
     }
     nodes[j+1]=b;dfs(first,b,j+1,next);
   }
 }
 void solve(Grid& g,int v,int count){keep=count;v0=v;grid=&g;
    n=g.side.size();d=py.G.degree[v];
    vector<int> adj; int u=0;
    for(char c:py.G.word){if(c==',')u++;else if(u==v)adj.push_back(c-'a');}
    vector<int> root(25,-1);
    for(int f=0;f<F;f++)for(int j=0;j<3;j++)if(py.G.face[f].i[j]==v)root[py.G.face[f].i[(j+1)%3]]=3*f+j;
    for(int j=0;j<d;j++){auto h=root[adj[j]];if(h<0)abort();add(g,j,h/3,h%3);}
    reparam();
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

struct FanSolver: Solver {
 double eval(const Vec& v,Vec& g,double sig) {
   evals++;
   features(v);
   double val=0;
   Row gr[E+NE] = {};
   for(int i=0;i<NE;i++){
     auto& B=grid[i];
     if(!mult[i]){
       val+=local<96>(B.p,coef[E+i].data(),sig,gr[E+i].data());
       continue;
     }
     double t[96];copy_n(B.p[L],96,t);fill_n(der[i],96,0.);
     for(int l=0;l<L;l++)for(int a=0;a<96;a++)t[a]+=B.p[l][a]*coef[E+i][l];
     double maxv=-1e30;
     for(int a=0;a<96;a++){
        double d=(t[a]-maxv)/sig;
        if(d>22){maxv=t[a];blend[i][a]=1;}
        else if(d< -22){blend[i][a]=0;}
        else {double y=exp(d);blend[i][a]=y/(1+y);maxv+=sig*log(1+y);}
        trace[i][a]=maxv;
     }
   }
   double dl[N],dm[E][NC]={},dw[E][PD]={};
   for(int i=0;i<N;i++)dl[i]=-2*M_PI;
   for(int center=0;center<25;center++){
     auto& block=storage[center];int n=block.n;
     alignas(64) double u[MAXBUF]={};
     for(int j=0;j<block.d;j++){
        const double* row=face[block.f[j]];
        for(int k=0;k<FT;k++){
           double c=row[k];
           for(int i=0;i<n;i++)u[i]+=c*block.feat[j][k][i];
        }
     }
     for(auto& c:extra[center])for(int i=0;i<n;i++)u[i]+=c.w*trace[c.id][c.top[i]];
     double mx=*max_element(u,u+n),sum=0;
     for(int i=0;i<n;i++){u[i]=dexp((u[i]-mx)/sig);sum+=u[i];}
     val+=mx+sig*log(sum);
     for(auto& c:extra[center])for(int i=0;i<n;i++)der[c.id][c.top[i]]+=c.w*u[i]/sum;
     for(int j=0;j<block.d;j++){
       int f=block.f[j];
       double grad[FT];
       for(int k=0;k<FT-1;k++){
          double c=0;for(int i=0;i<n;i++)c+=u[i]*block.feat[j][k][i];grad[k]=c/sum;
       }
       auto& a=G.face[f];
       for(int z=0;z<3;z++){
          int i=a.i[z],e=a.e[z];dl[i]+=grad[3*L+z];
          for(int h=0;h<PD;h++)dw[e][h]+=grad[FB+PD*z+h];
          for(int l=0;l<L;l++)gr[e][l]+=grad[L*z+l];
          for(int k=0;k<NC;k++)dm[e][k]+=grad[3*L+3+NC*z+k]*(k<3+K?1:a.sign[z]);
       }
     }
   }
   for(int i=0;i<NE;i++)if(mult[i]){
      double cur=0;
      for(int a=95;a>=0;a--){
        cur+=der[i][a];double p=cur*blend[i][a];cur-=p;
        for(int l=0;l<L;l++)gr[E+i][l]+=p*grid[i].p[l][a];
      }
   }
   for(int i=0;i<N;i++)val-=2*M_PI*par.lam[i];
   for(int u=0;u<DY;u++){double t=v[u]*scale[u];g[u]=t;val+=.5*double(t)*t;}
   if(!sig)return val;
   for(int e=0;e<NE+E;e++){
     auto p=e<E?G.edge[e]:G.other[e-E];
     for(int l=0;l<L;l++){
       double c=gr[e][l];
       int a=(l*N+p.i)*R,b=(l*N+p.j)*R;
       for(int r=0;r<R;r++){
         g[a+r]+=par.t[l][p.j][r]*c;g[b+r]+=par.t[l][p.i][r]*c;
       }
     }
   }
   for(int u=0;u<DY;u++)g[u]*=scale[u];
   double s=0;
   for(int i=0;i<N;i++){s+=dl[i];g[DY+i]=sv*dl[i];}
   g[DL]=wlam*s;
   for(int e=0;e<E;e++)for(int z=0;z<NC;z++) {
      int u=DM+NC*e+z; g[u]=(z<3+K && v[u]<=0 && dm[e][z]>0)?0:scale[u]*dm[e][z];
   }
   for(int u=DR;u<D;u++)g[u]=scale[u]*dw[(u-DR)/PD][(u-DR)%PD];
   if(prox>0)for(int u=0;u<D;u++){
      double t=v[u]-previous[u];val+=prox*t*t;g[u]+=2*prox*t;
   }
   return val;
 }
 double fit(double sig,int steps){
   constexpr int M=12;
   Vec g,d,trial,gt;
   struct Curv {Vec s,y;double rho,alpha;};
   Curv hist[M];
   int head=0,used=0;
   double scaling=.002;
   previous=x;double v=eval(x,g,sig);
   for(int it=0;it<steps;it++){
     d=g;
     for(int j=0;j<used;j++){Curv &h=hist[(head+M-1-j)%M];h.alpha=h.rho*dot(d,h.s); axpy(d,-h.alpha,h.y);}
     for(int k=0;k<D;k++)d[k]*=scaling;
     for(int j=used-1;j>=0;j--){Curv &h=hist[(head+M-1-j)%M];double b=h.rho*dot(d,h.y);axpy(d,h.alpha-b,h.s);}
     double step=min(1.,.004/sqrt(1.e-30+dot(d,d)));double w=0;
     for(int ls=0;ls<10;ls++){
       for(int k=0;k<D;k++)trial[k]=x[k]-step*d[k];
       for(int k=DM;k<DR;k+=NC)for(int z=0;z<3+K;z++)trial[k+z]=max(0.0,trial[k+z]);
       w=eval(trial,gt,sig);
       if(w<=v+1.e-11 || ls==9)break;
       step*=.4;
     }
     Curv &h=hist[head];
     for(int k=0;k<D;k++){h.s[k]=trial[k]-x[k];h.y[k]=gt[k]-g[k];}
     double den=dot(h.s,h.y);
     if(den>1.e-13){scaling=den/dot(h.y,h.y);h.rho=1/den; head=(head+1)%M;used=min(used+1,M);}
     else {used=0;scaling=.0002;}
     x=trial; v=w;g=gt;
   }
   return -v-U;
 }
};

static FanSolver fan;
static double scan(Grid& g,int slot,int add){
  py.loadparams(fan.par);
  double v=py.rescore(g,-1,1);maxima();
  long long visits=0;
  for(int i=0;i<N;i++){
     Tables t;t.solve(g,i,add);
     v+=(t.simple-t.chosen[0].score)/3;
     if(!t.ns)abort();
     if(slot>=0)t.install(slot);
     visits+=t.visits;
  }
  return v;
}
int main(int argc,char**argv){
 if(argc<6)return 1;
 int steps=atoi(argv[3]),rounds=atoi(argv[4]),h=atoi(argv[5]); medium.make(h);valid.make(argc>6?atoi(argv[6]):10);
 int id;string word;
 while(cin>>id>>word){
   if(!py.G.parse(word)||!fan.G.parse(word))abort();
   py.init(.4);py.reset();py.grids();fan.init(.4);fan.reset();fan.grids();
   Params p{};
   ifstream f(string(argv[1])+"/"+to_string(id),ios::binary);
   if(!f.read((char*)&p,sizeof(p)-sizeof(p.weights)))continue;
   if(f.peek()!=EOF)f.read((char*)p.weights,sizeof p.weights);fan.loadparams(p);fan.features(fan.x);setup();
   double t0=ms(),old=scan(valid,-1,1);double best=old;Params ans=p;
   for(int k=0;k<=rounds;k++){
      bool full=k>=rounds-4;
      int slot=min(k,9);
      if(k>=10)for(auto& block:storage)for(int j=0;j<block.d;j++)for(int l=0;l<FT;l++)for(int i=0;i<72;i++)block.feat[j][l][i]=block.feat[j][l][i+8];
      if(k>=10)for(auto& center:extra)for(auto& e:center)for(int j=0;j<72;j++)e.top[j]=e.top[j+8];
      fan.features(fan.x);
      double saved=scan(full?valid:medium,slot*8,8);
      if(k==rounds){saved=scan(valid,-1,1);ans=fan.par;best=saved;}

      if(k==rounds)break;
      fan.prox=.005;
      double fit=fan.fit(.000010*pow(.02,double(k)/rounds),steps);
      cerr<<id<<" "<<k<<" "<<saved<<" "<<fit<<" "<<ms()-t0<<endl;
   }
   cout<<setprecision(9)<<id<<" "<<old<<" "<<best<<" "<<(ms()-t0)*.001<<endl;
   ofstream out(string(argv[2])+"/"+to_string(id),ios::binary);out.write((char*)&ans,sizeof ans);
 }
}
