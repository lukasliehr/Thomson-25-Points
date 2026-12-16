/* Directed verification of force equations coupled to a labelled cell.
   Build with C++20 as in the accompanying README. */
#include "../cells/enclose.h"
#include <fstream>
#include <iomanip>
#include <iostream>
namespace cert {
constexpr int Np=300, Dim=Np*3;
static Z M[Dim][Dim], R[Dim][Dim];
static double proposal[Dim][Dim];
static I terms[Np][9];
static int next_index;
static Z readint(std::istream &in, int bits) {
    Z v; check(bool(in>>v) && v>=-(Z(1)<<bits) && v<=(Z(1)<<bits)); return v;
}
static void psd() {
    // The doubles only supply an integer proposal. Verify M*2^-42 - RR^t*2^-90
    // by exact diagonal dominance. Subtract 2^-30 while choosing R.
    for(int i=0;i<Dim;i++) for(int j=0;j<=i;j++) {
        double x=std::ldexp(double(M[i][j]-(i==j?4096:0)),-42);
        for(int k=0;k<j;k++)x-=proposal[i][k]*proposal[j][k];
        if(i==j) check(x>0);
        double v=i==j?std::sqrt(x):x/proposal[j][j];
        check(std::abs(v)<8);
        proposal[i][j]=v;
        R[i][j]=std::llround(std::ldexp(v,45));
        check(R[i][j]>=-(Z(1)<<48) && R[i][j]<=(Z(1)<<48));
    }
    Wide gap[Dim]{};
    for(int i=0;i<Dim;i++) for(int j=0;j<=i;j++) {
        // |M_ij| <= 2^44. The dot product is bounded by 900*2^96.
        Wide v=Wide(M[i][j])*(Wide(1)<<48);
        for(int k=0;k<=j;k++)v-=Wide(R[i][k])*R[j][k];
        if(i==j) gap[i]+=v;
        else { if(v>0)v=-v;gap[i]+=v;gap[j]+=v; }
    }
    for(Wide x:gap)check(x>=0);
}
static void equations(std::istream& in,const Graph& g) {
    Z w[25][25];
    int pair[25][25]{};
    I center[Dim];
    for(int i=0;i<25;i++) for(int j=0;j<25;j++) {
        w[i][j]=readint(in,38);
        if(i==j)check(w[i][j]==0);
    }
    for(int e=0;e<Np;e++) {
        auto [i,j,dist]=e<E?g.edge[e]:g.other[e-E];
        pair[i][j]=pair[j][i]=e;
        // Exact term on the two distinguished endpoints of the pair.
        I a=point(4*(w[i][j]+w[j][i]));
        terms[e][1]=-a;terms[e][8]=a/4;
        for(int k=0;k<3;k++)center[3*e+k]=point(readint(in,35)*1024);
        for(int u=0;u<3;u++)for(int v=0;v<=u;v++) {
            Z h=readint(in,44);M[3*e+u][3*e+v]=M[3*e+v][3*e+u]=h;
        }
        // Quadratic B block. Reduce at = a-b/2 and bt = b-r/2.
        auto b=[&](int u,int v){return point(M[3*e+u][3*e+v]);};
        auto &q=terms[e];
        q[4]=b(0,0);q[5]=2*b(0,1);q[6]=b(1,1);q[7]=b(2,2);
        q[0]=2*b(0,2);q[1]=q[1]-b(0,2)+2*b(1,2);q[8]=q[8]-b(1,2);
    }
    // Subtract H from B. Each pair of distinct incident edges has one
    // common endpoint i, so each specified entry is assigned exactly once.
    for(int i=0;i<25;i++)for(int j=0;j<25;j++)if(j!=i)
      for(int k=0;k<25;k++)if(k!=i&&k!=j) {
        int u=3*pair[i][j],v=3*pair[i][k]+2;
        M[u][v]=M[v][u]=2*(w[j][k]-w[i][k]);
        M[u+1][v]=M[v][u+1]=w[i][k];
    }
    psd();
    for(int i=0;i<Dim;i++) {
        I x;
        for(int j=0;j<Dim;j++) if(M[i][j])x=x+point(M[i][j])*center[j];
        terms[i/3][i%3]=terms[i/3][i%3]-2*x;
        terms[i/3][3]=terms[i/3][3]+x*center[i];
    }
}
struct ForcePoly: Poly {
    int index=next_index++;
    std::pair<I,I> eval(const Basis& basis,const Segment& s) const {
        auto [v,d]=Poly::eval(basis,s);
        check(index>=0&&index<Np);auto &q=terms[index];
        I r=s.m,b=r.inv(),a=b*sq(b),t=1-sq(r)/2;
        v=v+q[0]*a+q[1]*b+q[2]*t+q[3]+q[4]*sq(a)+q[5]*a*b+q[6]*sq(b)+q[7]*sq(t)+q[8]*r;
        r=s.d;b=r.inv();a=b*sq(b);t=1-sq(r)/2;
        I grad=q[8]-(3*q[0]*a+q[1]*b+6*q[4]*sq(a)+4*q[5]*a*b+2*q[6]*sq(b))*b
                 - r*(q[2]+2*q[7]*t);
        return {v,d+s.h*grad};
    }
};
}
// bounds.h constructs exactly one array p[300] in the graph's pair order.
#define Poly ForcePoly
#include "../cells/bounds.h"
#undef Poly
#include "sample.h"
int main(int argc,char**argv){
    using namespace cert;
    check(argc==2);
    std::ifstream in(argv[1]);
    int id,e,hi,eps;std::string word;
    check(bool(in>>id>>word>>e>>hi>>eps));
    Graph g;check(g.parse(word));
    check(e>=0&&e<69&&580<hi&&hi<=1175&&eps>0&&eps<=2000);
    equations(in,g);
    Witness w;
    for(auto& a:w.y)for(auto& b:a)for(auto& z:b)z=readint(in,23);
    for(auto& x:w.lam)x=readint(in,23);
    for(auto& a:w.edge)for(auto& x:a)x=readint(in,23);

    Range box[300];
    int bounds[]={0,0,925,1200,1500,1750};
    for(int j=69;j<300;j++) box[j]={bounds[std::min(5,g.other[j-69].d)],2000};
    box[e].hi=hi;
    I no_force=without_force_upper(in,g,w,box);
    in>>std::ws;check(in.eof());
    std::cout<<"Without the force terms the fixed score is at most "
             <<no_force.b<<" / 2^42"<<std::endl;
    check(Wide(no_force.b)*10000 < Wide(2438122)*cert::U);
    Proof proof;
    Z err=cert::U*eps/1000000;
    I lower=proof.bound(g,w,box,err,err/150);
    check(next_index==300);
    std::cout<<id<<" "<<e<<" "<<hi<<" "<<lower.a<<" "<<std::setprecision(12)
             <<lower.a/double(cert::U)-243.8127603<<" "<<proof.visits<<" "<<proof.univ<<std::endl;
    return Wide(lower.a)*10000000>Wide(2438127603LL)*cert::U?0:1;
}
