// Optional free adjustments for the three vertex multipliers and six transfer
// multipliers belonging to the distinguished face. A shift in the local
// intercept compensates every change on the centered comparison system.
struct AngLink {
    int pos,row,atom,j;
};
struct alignas(64) AngMobile {
    alignas(64) float sg[ANG_PAD]{};
    alignas(64) float dv[9][ANG_PAD]{}, dg[9][ANG_PAD]{};
    double center[9]{};
    vector<AngLink> links;
};
AngMobile mobile[F];
double angRate=angSetting("UPDATE",1.);
double angSmooth=angSetting("SMOOTH",.04e-6);
int angDelay=int(angSetting("DELAY",4)),angEpoch=0;
bool moving()const{return angActive&&angEpoch>=angDelay&&angRate>0;}
void mobileLoad(){
    for(int k=0;k<ANG_COUNT;k++)for(int j=0;j<ANG_EXTRA;j++){
        int i=DA+ANG_COUNT+k*ANG_EXTRA+j;
        x[i]=0;scale[i]=angRate>0?angRate*(j<3?.0005:.002):1.;
    }
}
void mobileCompile(){
    angEpoch=0;
    for(int f=0;f<F;f++){
        auto& m=mobile[f];m.links.clear();
        memset(m.dv,0,sizeof m.dv);
        const auto& a=G.face[f];
        for(int k=0;k<angState.size;k++){
            const auto& t=G.face[angState.atom[k].target];
            m.sg[k]=angState.atom[k].target==f?-1.f:1.f;
            for(int j=0;j<3;j++)for(int h=0;h<3;h++){
                int pos=DA+ANG_COUNT+k*ANG_EXTRA+h;
                if(a.i[j]==t.i[h])m.links.push_back({pos,a.i[j],k,j});
                if(a.e[j]==t.e[h]){
                    m.links.push_back({pos+3,N+a.e[j],k,j+3});
                    if(opts.degree!=1)m.links.push_back({pos+6,N+E+a.e[j],k,j+6});
                }
            }
        }
    }
}
void mobileUnpack(const Vec& v){
    if(!moving())return;
    for(auto& m:mobile){
        memset(m.dg,0,sizeof m.dg);
        for(auto& z:m.links)m.dv[z.j][z.atom]=float(scale[z.pos]*v[z.pos]);
    }
}
void mobileSample(int f, Sample& s)const{
    const auto& m=mobile[f];
    for(int j=0;j<9;j++){
        double t;
        if(j<3)t=s.corner[j];
        else if(j<6)t=G.face[f].sign[j-3]*s.y[j-3];
        else t=G.face[f].sign[j-6]*fabs(s.y[j-6]-angState.knot[G.face[f].e[j-6]]);
        s.angY[j]=float(t-m.center[j]);
    }
}
F16 moved(int f,const Sample& s,int k)const{
    F16 v=_mm512_load_ps(angBuf.w+k)*_mm512_load_ps(s.ang+k);
    for(int j=0;j<9;j++)v+=all(s.angY[j])*_mm512_load_ps(mobile[f].dv[j]+k);
    return v;
}
double mobileFace(int f,const Sample& s)const{
    F16 t=all(0);
    for(int k=0;k<ANG_PAD;k+=16){
        F16 z=moved(f,s,k);
        t+=_mm512_load_ps(mobile[f].sg+k)*_mm512_sqrt_ps(z*z+all(angSmooth*angSmooth));
    }
    return _mm512_reduce_add_ps(t);
}
void mobileBack(int f,const Sample& s,double w){
    auto& m=mobile[f];
    for(int k=0;k<ANG_PAD;k+=16){
        F16 z=moved(f,s,k);
        F16 t=all(w)*_mm512_load_ps(m.sg+k)*z*_mm512_rsqrt14_ps(z*z+all(angSmooth*angSmooth));
        _mm512_store_ps(angBuf.g+k,_mm512_load_ps(angBuf.g+k)+t*_mm512_load_ps(s.ang+k));
        for(int j=0;j<9;j++)_mm512_store_ps(m.dg[j]+k,_mm512_load_ps(m.dg[j]+k)+t*all(s.angY[j]));
    }
}
void mobileFinish(Vec& g){
    fill(g.v+DA+ANG_COUNT,g.v+D,0.);
    if(!moving())return;
    for(auto& m:mobile)for(auto& z:m.links)g[z.pos]+=scale[z.pos]*m.dg[z.j][z.atom];
}
void mobileStore(){
    if(!moving())return;
    for(int k=0;k<angSaved.size;k++){
        auto& a=angSaved.atom[k];
        for(double& z:a.offset)z*=a.weight;
        for(double& z:a.lambda)z*=a.weight;
        a.weight=1.;
        const auto& t=G.face[a.target];
        for(int j=0;j<3;j++){
            int i=DA+ANG_COUNT+k*ANG_EXTRA+j;
            a.lambda[t.i[j]]+=scale[i]*x[i];
            a.lambda[N+t.e[j]]+=scale[i+3]*x[i+3];
            if(opts.degree!=1)a.lambda[N+E+t.e[j]]+=scale[i+6]*x[i+6];
        }
    }
    for(int f=0;f<F;f++)for(auto& z:mobile[f].links)
        angSaved.atom[z.atom].offset[f]-=mobile[f].center[z.j]*scale[z.pos]*x[z.pos];
}
double movedExact(int f,const double* y,const double* s)const{
    const auto& a=G.face[f];
    double t=0;
    for(int k=0;k<angSaved.size;k++){
        const auto& atom=angSaved.atom[k];
        double d=atom.offset[f];
        for(int j=0;j<3;j++){
            d+=atom.lambda[a.i[j]]*(s[(j+1)%3]+s[(j+2)%3]);
            d+=a.sign[j]*(atom.lambda[N+a.e[j]]*y[j]+atom.lambda[N+E+a.e[j]]*fabs(y[j]-angSaved.knot[a.e[j]]));
        }
        t+=(atom.target==f?-1.:1.)*fabs(d);
    }
    return t;
}
void movedRefresh(int f, AngEval& e){
    const auto& a=G.face[f];e.count=0;
    for(int s=1;s>=-1;s-=2){
        for(int k=0;k<angSaved.size;k++){
            const auto& atom=angSaved.atom[k];if((atom.target==f?-1:1)!=s)continue;
            int n=e.count;
            bool nonzero=atom.offset[f]!=0;
            e.m[0][n]=atom.offset[f];
            const double* z=atom.lambda;
            for(int j=0;j<3;j++){
                e.m[1+j][n]=z[a.i[(j+1)%3]]+z[a.i[(j+2)%3]];
                e.m[4+j][n]=a.sign[j]*z[N+a.e[j]];
                e.m[7+j][n]=a.sign[j]*z[N+E+a.e[j]];
                nonzero|=e.m[1+j][n]!=0||e.m[4+j][n]!=0||e.m[7+j][n]!=0;
            }
            if(nonzero)++e.count;
        }
        if(s==1)e.npos=e.count;
    }
}
