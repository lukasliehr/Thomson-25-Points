// Last few smooth sample distributions from a fit. The marginals need not be jointly realizable.
void angRecord(int f,const double* u,int n,double total){
    if(!angTrace)return;
    const double r=angTrace==1?0.:.92;
    for(int i=0;i<n;i++)angEmpirical[f][i]=r*angEmpirical[f][i]+(1-r)*u[i]/total;
    if(f==F-1)angTrace++;
}
void angObserve(double sig,int steps){
    double t=clock();
    angTrace=1;
    if(steps>0)fit(sig,steps); else { Vec g;eval(x,g,sig); }
    angTrace=0;
    angRecordSeconds+=(clock()-t)/CLOCKS_PER_SEC;
}

struct AngMom {
    double cov[AG_P][AG_P]{}, center[AG_P]{}, l[AG_P][AG_P]{};
    int row[AG_P]{};
};
struct AngDirection {
    AngAtom a{};
    double score;
};
double angFeatures(const Sample& s,int j,const Face& a,const AngFrame& frame){
    if(j<3)return s.corner[j];
    if(j<6)return a.sign[j-3]*s.y[j-3];
    return a.sign[j-6]*fabs(s.y[j-6]-frame.knot[a.e[j-6]]);
}
void angMoments(AngMom* m,AngFrame& frame,bool frozen=false){
    int len=opts.degree==1?6:9;
    if(!frozen&&opts.degree!=1){
        fill_n(frame.knot,E,0.);
        for(int f=0;f<F;f++)for(int j=0;j<3;j++)for(int i=0;i<int(sel[f].size());i++)
            frame.knot[G.face[f].e[j]]+=.5*angEmpirical[f][i]*sel[f][i].y[j];
    }
    double sums[AG_N]={}; int shares[AG_N]={};
    for(int i=0;i<N;i++)sums[i]=2*M_PI;
    for(int f=0;f<F;f++){
        AngMom& z=m[f]; const Face& a=G.face[f];
        for(int j=0;j<3;j++){
            z.row[j]=a.i[j];
            z.row[3+j]=N+a.e[j];z.row[6+j]=N+E+a.e[j];
        }
        for(int i=0;i<int(sel[f].size());i++)for(int j=0;j<len;j++)
            z.center[j]+=angEmpirical[f][i]*angFeatures(sel[f][i],j,a,frame);
        for(int j=0;j<len;j++){sums[z.row[j]]-=z.center[j];shares[z.row[j]]++;}
    }
    for(int f=0;f<F;f++){
        AngMom& z=m[f]; const Face& a=G.face[f];
        for(int j=0;j<len;j++)z.center[j]+=sums[z.row[j]]/shares[z.row[j]];
        for(int i=0;i<int(sel[f].size());i++){
            double b[AG_P];
            for(int j=0;j<len;j++)b[j]=angFeatures(sel[f][i],j,a,frame)-z.center[j];
            for(int j=0;j<len;j++)for(int k=0;k<len;k++)z.cov[j][k]+=angEmpirical[f][i]*b[j]*b[k];
        }
        for(int j=0;j<len;j++)for(int k=0;k<=j;k++){
            double u=z.cov[j][k]+(j==k?opts.reg:0.);
            for(int h=0;h<k;h++)u-=z.l[j][h]*z.l[k][h];
            z.l[j][k]=k==j?sqrt(u):u/z.l[k][k];
        }
    }
}
static constexpr int AG_STRIDE=(AG_N+7)/8*8;
static bool angSolve(double H[][AG_STRIDE],double Rhs[][16],int d){
    for(int i=0;i<d;i++){
        if(!(H[i][i]>1e-20))return false;
        double t=1/sqrt(H[i][i]);
        for(int j=i;j<d;j++)H[i][j]*=t;
        for(int j=0;j<16;j++)Rhs[i][j]*=t;
        for(int j=i+1;j<d;j++){
            double a=H[i][j];
            for(int k=i+1;k<d;k++)H[j][k]-=H[i][k]*a;
            for(int k=0;k<16;k++)Rhs[j][k]-=Rhs[i][k]*a;
        }
    }
    for(int i=d-1;i>=0;i--){
        double t=1/H[i][i];
        for(int j=0;j<16;j++)Rhs[i][j]*=t;
        for(int j=0;j<i;j++)for(int k=0;k<16;k++)Rhs[j][k]-=H[j][i]*Rhs[i][k];
    }
    return true;
}
static void angEigen(double h[][16],int len,double* v){
    // Largest eigenvector of a positive definite 6x6 or 9x9 matrix.
    double Q[AG_P][AG_P]={};
    for(int i=0;i<len;i++)Q[i][i]=1;
    for(int step=0;step<7;step++){
        double shift=0;
        for(int i=0;i<len;i++)for(int j=i+1;j<len;j++){
            double b=h[i][j];shift+=fabs(b);
            if(fabs(b)<1e-15)continue;
            double r=(h[j][j]-h[i][i])/(2*b);
            double t=copysign(1./(fabs(r)+sqrt(1+r*r)),r);
            double c=1./sqrt(1+t*t),s=c*t;
            auto turn=[&](double& a,double& b){double u=c*a-s*b;b=s*a+c*b;a=u;};
            for(int k=0;k<len;k++)turn(h[k][i],h[k][j]);
            for(int k=0;k<len;k++)turn(h[i][k],h[j][k]),turn(Q[k][i],Q[k][j]);
        }
        if(shift<1e-12)break;
    }
    int b=0;
    for(int j=1;j<len;j++)if(h[j][j]>h[b][b])b=j;
    for(int i=0;i<len;i++)v[i]=Q[i][b];
}

bool angChoose(int target,const AngMom* m,AngDirection& out){
    bool included[AG_N]={};const Face& a=G.face[target];
    for(int i:a.i)included[i]=true;
    for(int ring=0;ring<opts.locality;ring++){
        bool prev[N];copy_n(included,N,prev);
        for(const auto& e:G.edge){
            if(prev[e.i])included[e.j]=true;
            if(prev[e.j])included[e.i]=true;
        }
    }
    for(int j=0;j<E;j++)if(included[G.edge[j].i]||included[G.edge[j].j]){
        included[N+j]=true;if(opts.degree!=1)included[N+E+j]=true;
    }
    int idx[AG_N],d=0;
    for(int i=0;i<AG_N;i++)idx[i]=included[i]?d++:-1;
    int len=opts.degree==1?6:9;
    double lambda[AG_N]={}, weight[F];fill_n(weight,F,1.);
    for(int round=0;round<=opts.loops;round++){
        alignas(64) static thread_local double H[AG_N][AG_STRIDE],Y[AG_N][16];
        memset(H,0,sizeof(H[0])*d);memset(Y,0,sizeof(Y[0])*d);
        for(int f=0;f<F;f++)for(int j=0;j<len;j++){
            int u=idx[m[f].row[j]];
            if(u<0)continue;
            H[u][u]+=weight[f]*opts.reg;
            for(int k=0;k<len;k++){
                int v=idx[m[f].row[k]];if(v>=0)H[u][v]+=weight[f]*m[f].cov[j][k];
            }
        }
        for(int j=0;j<len;j++)copy_n(m[target].l[j],len,Y[idx[m[target].row[j]]]);
        if(!angSolve(H,Y,d))return false;
        double mat[AG_P][16]={},v[AG_P];
        for(int j=0;j<len;j++)for(int k=0;k<len;k++)for(int l=0;l<len;l++)
            mat[k][l]+=m[target].l[j][k]*Y[idx[m[target].row[j]]][l];
        angEigen(mat,len,v);
        for(int i=0;i<AG_N;i++)if(idx[i]>=0){
            lambda[i]=0;for(int k=0;k<len;k++)lambda[i]+=Y[idx[i]][k]*v[k];
        }
        double t[F];
        for(int f=0;f<F;f++){
            double c=0;
            for(int j=0;j<len;j++){
                double b=0;
                for(int k=j;k<len;k++)b+=m[f].l[k][j]*lambda[m[f].row[k]];
                c+=b*b;
            }
            t[f]=sqrt(c);
        }
        if(t[target]<1e-12)return false;
        double sum=0;
        for(int f=0;f<F;f++)if(f!=target){sum+=t[f];weight[f]=1./(t[f]+2.e-6*t[target]);}
        weight[target]=1./max(sum,1.e-12);
    }
    double amax=0;
    for(double z:lambda)amax=max(amax,fabs(z));
    for(double& z:lambda)if(fabs(z)<opts.trim*amax)z=0;
    double gain=0,sd=0;
    for(int f=0;f<F;f++){
        double q=0;
        for(int j=0;j<len;j++)for(int k=0;k<len;k++)q+=lambda[m[f].row[j]]*m[f].cov[j][k]*lambda[m[f].row[k]];
        if(f==target)sd=sqrt(max(0.,q));else gain+=sqrt(max(0.,q));
    }
    if(sd<1e-7*amax)return false;
    out.a.target=target;
    out.score=1-gain/sd;
    for(int i=0;i<AG_N;i++)out.a.lambda[i]=lambda[i]/sd;
    for(int f=0;f<F;f++){
        out.a.offset[f]=0;
        for(int j=0;j<len;j++)out.a.offset[f]-=out.a.lambda[m[f].row[j]]*m[f].center[j];
    }
    return true;
}

void angInit(double sig=2.e-6,int steps=30){
    angObserve(sig,steps);
    double t=clock();
    AngFrame frame{};AngMom m[F]{};
    angMoments(m,frame);
#ifdef ANG_TRAIN
    for(int f=0;f<F;f++)copy_n(m[f].center,AG_P,mobile[f].center);
#endif
    vector<AngDirection> choices;
    for(int i=0;i<F;i++){
        AngDirection choice{};
        if(angChoose(i,m,choice))choices.push_back(choice);
    }
    sort(choices.begin(),choices.end(),[](auto& a,auto& b){return a.score>b.score;});
    for(auto& q:choices)if(frame.size<opts.keep&&frame.size<ANG_COUNT)frame.atom[frame.size++]=q.a;
    angActivate(frame);
    angInitSeconds+=(clock()-t)/CLOCKS_PER_SEC;
}

// Branch continuation. Preserve the most useful inherited inequalities and add
// columns separated by the residual width of the child's empirical optimum.
void angRefocus(double sig,int steps,double mix,int reserve) {
    angObserve(sig,steps);unpack(x);angStore();
    AngFrame frame{};AngMom m[F]{};
    copy_n(angSaved.knot,E,frame.knot);
    angMoments(m,frame,true);
    int len=opts.degree==1?6:9;
#ifdef ANG_TRAIN
    for(int f=0;f<F;f++)copy_n(m[f].center,AG_P,mobile[f].center);
#endif
    vector<pair<double,int>> priority;
    for(int k=0;k<angSaved.size;k++){
        auto& a=angSaved.atom[k];
        double variance=0;
        for(int f=0;f<F;f++){
            double shift=0;
            for(int j=0;j<len;j++){
                double z=a.lambda[m[f].row[j]];
                shift-=z*m[f].center[j];
                if(f==a.target)for(int h=0;h<len;h++)variance+=z*a.lambda[m[f].row[h]]*m[f].cov[j][h];
            }
            a.offset[f]+=mix*(shift-a.offset[f]);
        }
        double r=sqrt(max(0.,variance));
        if(r*a.weight<1.e-7)continue;
        // A unit amplitude now represents a unit RMS on the new target.
        double factor=clamp(r,1.e-6,1.e6);
        for(double& z:a.lambda)z/=factor;
        for(double& z:a.offset)z/=factor;
        a.weight*=factor;
        priority.push_back({a.weight,k});
    }
    sort(priority.begin(),priority.end(),greater<>());
    for(auto [r,k]:priority)if(frame.size<ANG_COUNT-reserve)frame.atom[frame.size++]=angSaved.atom[k];
    vector<AngDirection> choices;
    for(int h=0;h<F;h++){
        AngDirection u{};
        if(angChoose(h,m,u)){
            double score=0;
            for(int f=0;f<F;f++)for(int i=0;i<int(sel[f].size());i++)if(angEmpirical[f][i]>1e-6){
                double z=u.a.offset[f];
                for(int j=0;j<len;j++)z+=u.a.lambda[m[f].row[j]]*angFeatures(sel[f][i],j,G.face[f],frame);
                score+=(f==h?1:-1)*fabs(z)*angEmpirical[f][i];
            }
            u.score=.25*u.score+.75*score;choices.push_back(u);
        }
    }
    sort(choices.begin(),choices.end(),[](auto& a,auto& b){return a.score>b.score;});
    for(auto& q:choices)if(frame.size<ANG_COUNT)frame.atom[frame.size++]=q.a;
    angActivate(frame);
}
