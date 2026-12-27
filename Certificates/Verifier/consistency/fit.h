#pragma once
#include "../cells/graph.h"
#define RANK 16
constexpr int K=12, MC=5+K,NC=MC+K;
#ifndef DL_ABSOLUTE
#define DL_ABSOLUTE 13
#endif
#define L DL_ABSOLUTE
#include <fstream>
#include <random>
#include <chrono>
#ifndef RANK
#define RANK 8
#endif
constexpr int R=RANK,DY=N*R*L,DL=DY+N,DM=DL+1,D=DM+NC*E;
constexpr int WARN=8;
using Vec=array<double,D>;
using Row=array<double,L+1>;
inline double dot(const Vec& a,const Vec& b){
 double t=0;
 for(int i=0;i<D;i++)t+=a[i]*b[i];
 return t;
}
inline void axpy(Vec& dst,double alpha,const Vec& src){
 for(int i=0;i<D;i++)dst[i]+=alpha*src[i];
}
inline double dexp(double x) { // numeric search only
 double y=max(0.0,1.f+x*(1.f/64));
 y*=y;y*=y;y*=y;y*=y;y*=y;y*=y;
 return y;
}
struct Sample {
 double d, p[L+1]; // P_l, -1/d
 Sample(double a):d(a) {
  double x=1-.5*a*a,t=x,s=1;
  for(int l=1;l<=L;l++){
    p[l-1]=t;
    double h=((2*l+1)*x*t-l*s)/(l+1);
    s=t;t=h;
  }
  p[L]=-1/a;
 }
};
constexpr int MAXG=96;
struct Points {
 int n=0; double p[L+1][MAXG];
 void add(double d) {
   Sample s(d);for(int l=0;l<=L;l++)p[l][n]=s.p[l];n++;
 }
};
constexpr int FT=3*L+4+3*NC, MAXSEL=128;
struct Node {
 double w[FT]{};
 Node(double a,double b,double c) {
    double x[3]={a,b,c},s[3];
    for(int j=0;j<3;j++){
       double d=x[j],e=x[(j+1)%3],f=x[(j+2)%3],t=d-.75;
       Sample y(d);
       for(int l=0;l<L;l++)w[L*j+l]=.5*y.p[l];
       w[FT-1]+=.5*y.p[L];
       s[j]=asin((e*e+f*f-d*d)/(e*f*sqrt(4-d*d)));
       int b=3*L+3+NC*j;
       w[b]=s[j];w[b+1]=s[j]*5*max(0.,d-.83);w[b+2]=s[j]*5*max(0.,d-1);
       w[b+3+K]=t;w[b+4+K]=t*t;
       for(int l=0;l<K;l++){
         double a=max(0.,1.-abs((d-.60)*20-l));
         w[b+3+l]=a*s[j];w[b+MC+l]=a;
       }
    }
    for(int j=0;j<3;j++)w[3*L+0+j]=s[(j+1)%3]+s[(j+2)%3];
 }
};
struct Table {
 int n=0;
 alignas(64) double v[FT][MAXSEL];
 void add(const Node& row) {
  assert(n<MAXSEL);
  for(int l=0;l<FT;l++)v[l][n]=row.w[l];
  n++;
 }
};
struct Grid {
    vector<array<double,3>> knots;
    vector<Node> nodes;
    vector<array<int,4>> map;
    vector<double> side;
    vector<array<double,3>> angle;
    void make(int step){
        side={.5838};
        for(int i=590;i<1175;i+=step)side.push_back(i*.001);
        for(int i=600;i<1175;i+=50)side.push_back(i*.001);
        side.push_back(1.175);side.push_back(.83);
        sort(side.begin(),side.end());side.erase(unique(side.begin(),side.end()),side.end());
        int n=side.size();
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++){
            double a=side[i],b=side[j],c=side[k];
            double D=4*b*b*c*c-pow(b*b+c*c-a*a,2);
            if(D<=0)continue;
            double R=a*b*c/sqrt(D);
            if(R<=.607){
                knots.push_back({a,b,c});
                int c0=clamp(int(10*a-5.3),0,6),c1=clamp(int(10*b-5.3),0,6),c2=clamp(int(10*c-5.3),0,6);
                map.push_back({i,j,k,c0*49+c1*7+c2});
                angle.push_back({asin((b*b+c*c-a*a)/(b*c*sqrt(4-a*a))),asin((a*a+c*c-b*b)/(a*c*sqrt(4-b*b))),asin((b*b+a*a-c*c)/(b*a*sqrt(4-c*c)))});
            }
        }
    }
} coarse,medium,valid;
struct Interval {double a,b;};
template<class T> void clear(T& t){ t={}; }
struct Params {
 double t[L][N][R],lam[N],m[E][NC];
};
struct Solver {
 Graph G;
 double scale[D];
 Vec x;
 // current objective
 Points grid[NE]; Interval bounds[300];
 Table *table;
 int nf;
 Params par;
 Row coef[E+NE];
 alignas(64) double face[F][FT];
 double wlam=.12,sv=.04,sm=.08;
 int evals=0;
 void init(double shift=0,int seed=42) {
   mt19937 gen(seed);normal_distribution<double> rnd;
   const double first[]={.819316,.691215,.562342,.435317,.315180,.203317,.106896};
   const double target[]={.778,.625,.479,.341,.22,.115,.039};
   for(int l=0;l<L;l++)for(int i=0;i<N;i++)for(int r=0;r<R;r++){
      int u=(l*N+i)*R+r;
      scale[u]=r||l>=7?.55:.035f/first[l];
      x[u]=(r||l>=7?.006f*rnd(gen):first[l]+shift*(target[l]-first[l]))/scale[u];
   }
   for(int i=0;i<N;i++){
     scale[DY+i]=sv;
     x[DY+i]=-shift*.022f*(G.degree[i]-5.5f)/sv;
   }
   scale[DL]=wlam;x[DL]=-.63f*shift/wlam;
   for(int i=DM;i<D;i++){
       int z=(i-DM)%NC;scale[i]=z<3||(z>=3+K&&z<MC)?sm:(z<3+K?.016:.008);x[i]=0;
   }
 }
 void features(const Vec& v){
   for(int l=0;l<L;l++)for(int i=0;i<N;i++)for(int r=0;r<R;r++){
      int u=(l*N+i)*R+r;
      par.t[l][i][r]=scale[u]*v[u];
   }
   for(int i=0;i<N;i++)par.lam[i]=sv*v[DY+i]+wlam*v[DL];
   for(int e=0;e<E;e++)for(int j=0;j<NC;j++){
      double m=scale[DM+NC*e+j]*v[DM+NC*e+j]; par.m[e][j]=j<3+K?max(0.0,m):m;
   }
   for(int e=0;e<E+NE;e++){
     auto p=e<E?G.edge[e]:G.other[e-E];
     for(int l=0;l<L;l++){
        double y=0;
        for(int r=0;r<R;r++)y+=par.t[l][p.i][r]*par.t[l][p.j][r];
        coef[e][l]=y;
     }
     coef[e][L]=1;
   }
   for(int f=0;f<F;f++){
      auto& a=G.face[f];
      for(int j=0;j<3;j++){
        int e=a.e[j];
        for(int l=0;l<L;l++)face[f][L*j+l]=coef[e][l];
        face[f][3*L+0+j]=par.lam[a.i[j]];
        for(int z=0;z<NC;z++)face[f][3*L+3+NC*j+z]=par.m[e][z]*(z<3+K?1:a.sign[j]);
      }
      face[f][FT-1]=1;
   }
 }

 void reset(){
    for(int e=0;e<E;e++)bounds[e]={.5838,1.175};
    const double mins[6]={0,0,.925,1.2,1.5,1.75};
    for(int e=0;e<NE;e++)bounds[E+e]={mins[min(5,G.other[e].d)],2};
 }
 void grids(){
    for(int i=0;i<NE;i++){
        auto [lo,hi]=bounds[E+i];
        grid[i].n=0;
        for(int j=0;j<96;j++)grid[i].add(lo+(hi-lo)*j/95.);
    }
 }
 void loadparams(Params p) {
    for(int u=0;u<DY;u++)x[u]=p.t[u/(25*R)][(u/R)%25][u%R]/scale[u];
    for(int i=0;i<25;i++)x[DY+i]=p.lam[i]/sv;
    x[DL]=0;for(int u=0;u<NC*69;u++)x[DM+u]=p.m[u/NC][u%NC]/scale[DM+u];
 }
 struct Peaks {
   double best[69][2], top[F];
   double nonedge[231][2];
 };
 double rescore(Grid& g,int slot,int add, Peaks*peaks=nullptr){
   features(x);double value=0;
   for(int f=0;f<F;f++){
     double best[48];int which[48];fill_n(best,add,-1e9);
     auto& fac=G.face[f];
     double top[343];int wh[343];fill_n(top,343,-1e9);
     int n=0;
     int ns=g.side.size();
     double q[3][150],m[3][150];
     for(int j=0;j<3;j++){
       int e=fac.e[j];
       auto &w=par.m[e]; auto &x=coef[e];
       for(int i=0;i<ns;i++){
          double r=g.side[i];
          Sample y(r);double v=y.p[L];
          for(int l=0;l<L;l++)v+=x[l]*y.p[l];
          double t=r-.75, a=t*(w[3+K]+t*w[4+K]);
          double h=par.lam[fac.i[(j+1)%3]]+par.lam[fac.i[(j+2)%3]]+w[0]+5*w[1]*max(0.,r-.83)+5*w[2]*max(0.,r-1.);
          for(int k=0;k<K;k++){
             double u=max(0.,1.-abs((r-.60)*20-k));
             a+=u*w[MC+k]; h+=u*w[3+k];
          }
          m[j][i]=h; q[j][i]=.5*v+fac.sign[j]*a;
          if(r<bounds[e].a-1e-8||r>bounds[e].b+1e-8)q[j][i]=-1e10;
       }
     }
     for(int i=0;i<(int)g.knots.size();i++){
       auto [a,b,c,cell]=g.map[i];auto [u,v,w]=g.angle[i];
       double t=q[0][a]+q[1][b]+q[2][c]+u*m[0][a]+v*m[1][b]+w*m[2][c];
       if(t>top[cell]){top[cell]=t;wh[cell]=i;}
     }
     for(int cell=0;cell<343;cell++){
       double t=top[cell];
       if(t<=best[0])continue;
       int i=wh[cell];
       int h=0;
       while(h+1<add && t>best[h+1]){best[h]=best[h+1];which[h]=which[h+1];h++;}
       best[h]=t;which[h]=i;n++;
     }
     if(!n)return -100;
     value+=best[add-1];
     if(peaks)for(int j=0;j<3;j++)peaks->best[fac.e[j]][fac.sign[j]>0]=g.knots[which[add-1]][j];
     if(slot>=0){
        table[f].n=slot;
        for(int h=0;h<add;h++){auto [a,b,c]=g.knots[which[best[h]<-1e8?add-1:h]];table[f].add(Node(a,b,c));}
     }
   }
   for(int i=0;i<N;i++)value-=2*M_PI*par.lam[i];
   for(int u=0;u<DY;u++){double t=x[u]*scale[u];value+=.5*t*t;}
   for(int e=0;e<NE;e++){
     double mx=-1e9;
     auto [lo,hi]=bounds[E+e];double opt=lo;
     for(int j=0;j<256;j++){
       double r=lo+(hi-lo)*j/255.;Sample a(r);
       double t=a.p[L];for(int l=0;l<L;l++)t+=a.p[l]*coef[E+e][l];
       if(t>mx){mx=t;opt=r;}
     }
     if(peaks){peaks->nonedge[e][0]=opt;peaks->nonedge[e][1]=mx;}
     value+=mx;
   }
   return -value-U;
 }
 template<int n,int H,int W> inline static double local(double (&a)[H][W], const double *row, double sig, double*grad) {
   alignas(64) double u[n];
   for(int i=0;i<n;i++)u[i]=a[H-1][i];
   for(int j=0;j<H-1;j++){
     double c=row[j];
     for(int i=0;i<n;i++)u[i]+=a[j][i]*c;
   }
   double M=u[0];
   for(int i=1;i<n;i++)M=max(M,u[i]);
   if(sig==0)return M;
   double sum=0;
   for(int i=0;i<n;i++){u[i]=dexp((u[i]-M)/sig);sum+=u[i];}
   for(int j=0;j<H-1;j++){
     double z=0;
     for(int i=0;i<n;i++)z+=u[i]*a[j][i];
     grad[j]=z/sum;
   }
   return M+sig*log(sum);
 }
 Vec previous; double prox=0;
 double eval(const Vec& v,Vec& g,double sig) {
   evals++;
   features(v);
   double val=0;
   Row gr[E+NE] = {};
   for(int i=0;i<NE;i++){
     auto& B=grid[i];
     val+=local<96>(B.p,coef[E+i].data(),sig,gr[E+i].data());
   }
   double dl[N],dm[E][NC]={};
   for(int i=0;i<N;i++)dl[i]=-2*M_PI;
   for(int f=0;f<F;f++){
     Table& t=table[nf?f:0]; double grad[FT];
     if(t.n==16)val+=local<16>(t.v,face[f],sig,grad);
     else if(t.n==32)val+=local<32>(t.v,face[f],sig,grad);
     else if(t.n==48)val+=local<48>(t.v,face[f],sig,grad);
     else if(t.n==64)val+=local<64>(t.v,face[f],sig,grad);
     else if(t.n==80)val+=local<80>(t.v,face[f],sig,grad);
     else if(t.n==96)val+=local<96>(t.v,face[f],sig,grad);
     else abort();
     if(!sig)continue;
     auto& a=G.face[f];
     for(int j=0;j<3;j++){
       int i=a.i[j],e=a.e[j];dl[i]+=grad[3*L+0+j];
       for(int l=0;l<L;l++)gr[e][l]+=grad[L*j+l];
       for(int z=0;z<NC;z++)dm[e][z]+=grad[3*L+3+NC*j+z]*(z<3+K?1:a.sign[j]);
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
     double step=1.f;double w=0;
     for(int ls=0;ls<10;ls++){
       for(int k=0;k<D;k++)trial[k]=x[k]-step*d[k];
       for(int k=DM;k<D;k+=NC)for(int z=0;z<3+K;z++)trial[k+z]=max(0.0,trial[k+z]);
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
static Solver py;
static Table tables[F];
static double ms(){return 1000.*clock()/CLOCKS_PER_SEC;}

#include <functional>
double solve(const Vec&start,int steps,int its){
  py.x=start;py.grids();py.table=tables;py.nf=1;py.evals=0;
  for(int j=0;j<its;j++){
     double t=py.rescore(j<2?coarse:medium,16*j,16);
     if(t<-90)return t;
     py.fit(.000006*pow(.5,j),steps);
  }
  return py.rescore(medium,-1,1);
}
