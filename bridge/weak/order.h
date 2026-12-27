// Fast heuristic scoring. Uses compressed monomials in seven variables.
// No decision of validity uses these floats, the choice of polynomials
// to try in a box is arbitrary.
constexpr int maxp=512;
struct Proto { int i,j,k,l; alignas(64) float weight[maxp]; };
static std::vector<Proto> mon;
static void make_scores(){
    for(int i=0;i<8;i++) for(int j=i;j<8;j++)for(int k=j;k<8;k++)for(int l=k;l<8;l++){
        auto &t=mon.emplace_back();
        t.i=i;t.j=j;t.k=k;t.l=l;
        double m=1;
        int last=-1, d=0;
        for(int x : {i,j,k,l}) if(x<7) {
            if(last!=x){last=x;d=0;}
            m/=++d;
        }
        for(int r=0;r<int(ps.size());r++){
            const auto &p=ps[r];
            double v=l<7?p.F[((i*7+j)*7+k)*7+l]:k<7?p.T[(i*7+j)*7+k]:j<7?p.H[i*7+j]:i<7?p.g[i]:p.f;
            t.weight[r]=float(v*m);
        }
    }
}
static void order(const Box& z,int *top,int count) {
    alignas(64) float v[maxp]={};
    float x[8];x[7]=1.f;
    for(int k=0;k<7;++k)x[k]=float(z.c[k]);
    int m=int(ps.size()),a=(m+15)/16*16;
    for(auto &t:mon){
        float r=(x[t.i]*x[t.j])*(x[t.k]*x[t.l]);
        for(int i=0;i<a;++i)v[i]+=r*t.weight[i];
    }
    for(int j=0;j<count;++j){
        int i=int(std::max_element(v,v+m)-v);
        top[j]=i;
        v[i]=-1.e30f;
    }
}
// Keep a stronger convex combination if it improves the box lower bound.
inline bool boost(Affine& a,double& lo,const Affine& b) {
    if(std::max(a.v,b.v)<lo) return false;
    double best=lo,opt=0;
    for(int j=0;j<n;++j) if(a.g[j]*b.g[j]<0){
        double t=a.g[j]/(a.g[j]-b.g[j]);
        if(!(0<t&&t<1))continue;
        double u=1-t, v=u*a.v+t*b.v;
        for(int i=0;i<n;++i)v-=std::abs(u*a.g[i]+t*b.g[i]);
        if(v>pad)return true;
        if(v>best){best=v;opt=t;}
    }
    if(opt>0){
        a.v=(1-opt)*a.v+opt*b.v;
        for(int i=0;i<n;++i)a.g[i]=(1-opt)*a.g[i]+opt*b.g[i];
        lo=best;
    }
    return false;
}
static thread_local int recent[3]={0,1,2};
inline void remember(int i){
    if(i!=recent[0]){
        if(i!=recent[1])recent[2]=recent[1];
        recent[1]=recent[0];recent[0]=i;
    }
}
