// Embedded in Fine. All data and formulae here are for numerical search only.
static constexpr int AG_N=N+2*E,AG_P=9;
bool angActive=false;
AngFrame angState{}, angSaved{};
struct AngFace {
    alignas(64) float mat[10][ANG_PAD];
    double val[10][ANG_PAD];
    float scale[ANG_PAD];
    int target[ANG_PAD], count=0;
};
AngFace angFaceData[F]{};
struct alignas(64) AngRows {
    float w[ANG_PAD], g[ANG_PAD];
};
AngRows angBuf{};
struct AngOpt {
    int locality=int(angSetting("RADIUS",0));
    int degree=int(angSetting("DEG",1));
    int loops=int(angSetting("IRLS",5));
    int keep=int(angSetting("KEEP",ANG_COUNT));
    double reg=angSetting("REG",8e-5), rate=angSetting("RATE",.003);
    double trim=angSetting("TRIM",1.e-4);
    int cheap=int(angSetting("CHEAP",0));
} opts;
double angInitSeconds=0, angRecordSeconds=0;
int angTrace=0;
double angEmpirical[F][CAP]={};

struct AngEval {
    alignas(64) float m[10][ANG_PAD];
    int count,npos;
};
AngEval angEval[F]{};
#ifdef ANG_TRAIN
#include "bridge/angfast/mobile.h"
#endif
void angLoad(){
#ifdef ANG_TRAIN
    mobileLoad();
#endif
    for(int k=0;k<ANG_COUNT;k++){
        scale[DA+k]=opts.rate;
        x[DA+k]=k < angState.size?angState.atom[k].weight:0.;
    }
}
void angStore(){
    if(!angActive){angSaved.size=0;return;}
    angSaved=angState;
    for(int k=0;k<angState.size;k++)angSaved.atom[k].weight=max(0.,x[DA+k]*scale[DA+k]);
#ifdef ANG_TRAIN
    mobileStore();
#endif
}
void angUnpack(const Vec& v){
#ifdef ANG_TRAIN
    mobileUnpack(v);
#endif
    if(!angActive)return;
    for(int k=0;k<ANG_COUNT;k++){
        angBuf.w[k]=max(0.,v[DA+k]*scale[DA+k]); angBuf.g[k]=0;
    }
}
double angFace(int f,const Sample& s)const{
#ifdef ANG_TRAIN
    if(moving())return mobileFace(f,s);
#endif
    F16 v=_mm512_setzero_ps();
    for(int k=0;k<ANG_PAD;k+=16){
        F16 z=_mm512_load_ps(s.ang+k);
#ifdef ANG_TRAIN
        z=_mm512_abs_ps(z)*_mm512_load_ps(mobile[f].sg+k);
#endif
        v+=z*_mm512_load_ps(angBuf.w+k);
    }
    return _mm512_reduce_add_ps(v);
}
void angFaceGrad(int f,const Sample& s,double w){
#ifdef ANG_TRAIN
    if(moving()){mobileBack(f,s,w);return;}
#endif
    for(int k=0;k<ANG_PAD;k+=16){
        F16 z=_mm512_load_ps(s.ang+k);
#ifdef ANG_TRAIN
        z=_mm512_abs_ps(z)*_mm512_load_ps(mobile[f].sg+k);
#endif
        F16 v=_mm512_load_ps(angBuf.g+k)+all(w)*z;
        _mm512_store_ps(angBuf.g+k,v);
    }
}
void angFinish(const Vec& v,Vec& g){
#ifdef ANG_TRAIN
    mobileFinish(g);
#endif
    for(int k=0;k<ANG_COUNT;k++)
        g[DA+k]=!angActive||k>=angState.size||(v[DA+k]<=0&&angBuf.g[k]>0)?0.:scale[DA+k]*angBuf.g[k];
}

void angCompile(){
#ifdef ANG_TRAIN
    mobileCompile();
#endif
    for(int f=0;f<F;f++){
        auto& fd=angFaceData[f];fd.count=0;
        const auto& a=G.face[f];
        for(int k=0;k<angState.size;k++){
            const auto& at=angState.atom[k];
            const double* z=at.lambda;
            int n=fd.count;
            fd.val[0][n]=at.offset[f];
            bool nz=at.offset[f]!=0;
            for(int j=0;j<3;j++){
                fd.val[1+j][n]=z[a.i[(j+1)%3]]+z[a.i[(j+2)%3]];
                fd.val[4+j][n]=a.sign[j]*z[N+a.e[j]];
                fd.val[7+j][n]=a.sign[j]*z[N+E+a.e[j]];
                nz |= fd.val[1+j][n]!=0||fd.val[4+j][n]!=0||fd.val[7+j][n]!=0;
            }
            if(nz){
                fd.target[n]=k;
                fd.scale[n]=at.target==f?-1.f:1.f;
                ++fd.count;
            }
        }
    }
}

double angValue(int f,int n,const double* y,const double* s)const{
    const auto& fd=angFaceData[f];
    double q=fd.val[0][n];
    for(int j=0;j<3;j++){
        q+=fd.val[1+j][n]*s[j]+fd.val[4+j][n]*y[j];
        q+=fd.val[7+j][n]*fabs(y[j]-angState.knot[G.face[f].e[j]]);
    }
    return fd.scale[n]*fabs(q);
}
double angExact(int f,const double* y,const double* s)const{
#ifdef ANG_TRAIN
    if(moving())return movedExact(f,y,s);
#endif
    const auto& fd=angFaceData[f]; double c=0;
    for(int n=0;n<fd.count;n++)c+=angValue(f,n,y,s)*angBuf.w[fd.target[n]];
    return c;
}
void angSample(int f,Sample& s)const{
    double b[3]; if(!angles(s.y,b,1.01*LIM))abort();
#ifdef ANG_TRAIN
    mobileSample(f,s);
#endif
    fill_n(s.ang,ANG_PAD,0.f);
    const auto& fd=angFaceData[f];
    for(int n=0;n<fd.count;n++){
#ifdef ANG_TRAIN
        double q=fd.val[0][n];
        for(int j=0;j<3;j++){
            q+=fd.val[1+j][n]*b[j]+fd.val[4+j][n]*s.y[j];
            q+=fd.val[7+j][n]*fabs(s.y[j]-angState.knot[G.face[f].e[j]]);
        }
        s.ang[fd.target[n]]=q;
#else
        s.ang[fd.target[n]]=angValue(f,n,s.y,b);
#endif
    }
}

void angRefresh(bool quick){
#ifdef ANG_TRAIN
    if(angActive){angEpoch++;if(angEpoch==angDelay)angStore();}
#endif
    for(int f=0;f<F;f++){
        auto& e=angEval[f]; const auto& fd=angFaceData[f];
#ifdef ANG_TRAIN
        if(moving()){movedRefresh(f,e);continue;}
#endif
        e.count=0;
        for(int s=1;s>=-1;s-=2){
            for(int n=0;n<fd.count;n++)if(fd.scale[n]==s&&angBuf.w[fd.target[n]]>0){
                double w=angBuf.w[fd.target[n]];
                for(int j=0;j<10;j++)e.m[j][e.count]=w*fd.val[j][n];
                ++e.count;
            }
            if(s==1)e.npos=e.count;
        }
    }
}
template<bool nonlinear>
F16 angCalc(int f,const F16* y,F16 a,F16 b,F16 c)const{
    const auto& e=angEval[f];
    F16 v=all(0), h[3];
    if(nonlinear)for(int j=0;j<3;j++)h[j]=_mm512_abs_ps(y[j]-all(angState.knot[G.face[f].e[j]]));
    for(int k=0;k<e.count;k++){
        F16 t=all(e.m[0][k])+a*all(e.m[1][k])+b*all(e.m[2][k])+c*all(e.m[3][k]);
        for(int j=0;j<3;j++)t+=y[j]*all(e.m[4+j][k]);
        if(nonlinear)for(int j=0;j<3;j++)t+=h[j]*all(e.m[7+j][k]);
        if(k<e.npos)v+=_mm512_abs_ps(t);else v-=_mm512_abs_ps(t);
    }
    return v;
}
F16 angVector(int f,const F16* y,F16 a,F16 b,F16 c)const{
    return opts.degree==1?angCalc<false>(f,y,a,b,c):angCalc<true>(f,y,a,b,c);
}
F16 angGrid(int f,int g,int i,int j,int h,const F16* y,const Geometry& q)const{
    return angVector(f,y,_mm512_load_ps(q.s[i][j]+h),_mm512_load_ps(q.s[j][i]+h),_mm512_load_ps(q.t[i][j]+h));
}

void angActivate(const AngFrame& frame){
    angState=frame; angActive=angState.size>0;
    angLoad();
    for(int k=0;k<ANG_COUNT;k++)x[DA+k]/=scale[DA+k];
    angUnpack(x);
    if(!angActive)return;
    angCompile();
    for(int f=0;f<F;f++)for(auto& s:sel[f])angSample(f,s);
}
#include "bridge/angfast/directions.h"
