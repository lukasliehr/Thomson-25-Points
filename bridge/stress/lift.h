#pragma once
// Discovery only. Schur complement for the 69 oriented cross products.
static double setting(const char* x, double alt) { char* p=getenv(x); return p?atof(p):alt; }
constexpr int MAX_EXTRA=1792;
struct Lift {
    static constexpr int P=E, d=N, R=32;
    struct Entry { int kind,i,j; double c; };
    struct Variable { Entry vals[16]; int m=0; double scale=0; };
    int nv=0;
    Variable a[MAX_EXTRA];
    // M and B give the square || M^(1/2) n - M^(-1/2) B X ||^2.
    double M[P][P], B[P][R], A[P][R], C[R][R];
    double K[P][P], logdet=0; // lower factor and determinant of M
    double W[F][4], gW[F][4];
    double barrier=0;
    bool enabled=false;
    const Graph* graph=nullptr;
    struct Wedge{int e,h,pair,sign;}; // edge numbers e,h, opposite pair and product of incidence signs
    vector<Wedge> wedges;
    double m[E],Dm[E],S[P][P],J[P][P],D[P][P];

    using Coords = array<double,3>;
    static Coords cross(const Coords& x,const Coords& y) {
        return {x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0]};
    }
    static double dot(const Coords& x,const Coords& y) {
        return x[0]*y[0]+x[1]*y[1]+x[2]*y[2];
    }
    void initialize(const Graph& G,istream& input,double* x){
        graph=&G;
        enabled=setting("ACTIVE",1);
        if(!enabled)return;
        Coords ref[N],normal[E];
        for(auto& q:ref)for(auto& t:q)input>>t;
        auto& f0=G.face[0];
        if(dot(ref[f0.i[0]],cross(ref[f0.i[1]],ref[f0.i[2]]))<0)for(auto& q:ref)q[0]*=-1;
        int local[E][4], ed[N][N]={};
        Coords pinv[E][4];
        for(int e=0;e<E;e++){
            int i=G.edge[e].i,j=G.edge[e].j;
            normal[e]=cross(ref[i],ref[j]); m[e]=dot(ref[i],ref[j]);
            local[e][0]=i;local[e][1]=j;
            ed[i][j]=e+1;ed[j][i]=-e-1;
        }
        for(const auto& f:G.face)for(int j=0;j<3;j++)
            local[f.e[j]][f.sign[j]>0?2:3]=f.i[j];
        for(int e=0;e<E;e++){
            Coords H[3]={};
            for(int i:local[e])for(int j=0;j<3;j++)for(int k=0;k<3;k++)H[j][k]+=ref[i][j]*ref[i][k];
            for(int j=0;j<3;j++){
                auto z=cross(H[(j+1)%3],H[(j+2)%3]);
                for(int h=0;h<4;h++)pinv[e][h][j]=dot(z,ref[local[e][h]])/dot(z,H[j]);
            }
        }
        // Center the coefficient changes on the displayed reference so singular directions can be approached.
        auto add=[&](int k,int i,int j,double c){
            auto& v=a[nv];v.vals[v.m++]={k,i,j,c};
        };
        auto center=[&](int e,Coords q,double c){
            for(int h=0;h<4;h++)add(1,e,local[e][h],c*dot(q,pinv[e][h]));
        };
        auto finish=[&](double s){
            if(!s){a[nv].m=0;return;}
            a[nv++].scale=s;
            if(nv>=MAX_EXTRA)abort();
        };
        const double scale=setting("SCALE",1.);
        for(int e=0;e<E;e++){
            add(0,e,e,1); center(e,normal[e],1.);
            x[nv]=setting("INIT",.01)/(.2*scale);
            finish(.2*scale);
        }
        for(int e=0;e<E;e++){
            add(2,e,e,1);finish(setting("SDL",.1)*scale);
        }
        for(const auto& f:G.face)for(int j=0;j<3;j++){
            int e=f.e[j],h=f.e[(j+1)%3];
            add(2,e,h,1);add(2,h,e,1);finish(setting("SAD",.05)*scale);
        }
        int pair[N][N];
        for(int e=0;e<E+NE;e++){
            auto p=e<E?G.edge[e]:G.other[e-E]; pair[p.i][p.j]=pair[p.j][p.i]=e;
        }
        for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(ed[i][j])
            for(int k=j+1;k<N;k++)if(ed[i][k]){
                int e=pair[i][j],h=pair[i][k];
                wedges.push_back({e,h,pair[j][k],ed[i][j]*ed[i][k]>0?1:-1});
                add(0,e,h,1); add(0,h,e,1);
                center(e,normal[h],1);center(h,normal[e],1);
                finish(setting("ADJ",.05)*scale);
            }
        for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(ed[i][j])
            for(int k=j+1;k<N;k++)if(ed[i][k]&&!ed[j][k]){
                auto wedge=[&](int u,int v){
                    int e=abs(ed[i][u])-1,s=ed[i][u]>0?1:-1;
                    add(1,e,v,s);center(e,ref[v],-s);
                };
                wedge(j,k);wedge(k,j);
                finish(setting("WEDGE",.05)*scale);
            }
        for(int e=0;e<E;e++){
            for(int i:local[e]){
                add(1,e,i,1); center(e,ref[i],-1);
                finish(setting("NULL",.05)*scale);
            }
            for(int i:local[e]){
                add(1,e,i,1);
                finish(setting("FREE",.015)*scale);
            }
        }
    }

    bool unpack(const double* x,double cf[][L],double& con){
        con=0;
        if(!enabled)return true;
        memset(M,0,sizeof M);memset(B,0,sizeof B);memset(D,0,sizeof D);
        for(int u=0;u<nv;u++){
            const auto& v=a[u];
            for(int k=0;k<v.m;k++){
                auto t=v.vals[k];
                (t.kind==2?D[t.i][t.j]:t.kind?B[t.i][t.j]:M[t.i][t.j])+=x[u]*v.scale*t.c;
            }
        }
        logdet=0;
        for(int i=0;i<P;i++){
            for(int j=0;j<=i;j++){
                double z=M[i][j]; for(int k=0;k<j;k++)z-=K[i][k]*K[j][k];
                if(i==j){if(!(z>1e-10))return false;K[i][i]=sqrt(z);logdet+=log(z);}
                else K[i][j]=z/K[j][j];
            }
        }
        memcpy(S,M,sizeof S);
        for(auto& w:wedges)S[w.e][w.h]=S[w.h][w.e]=w.sign*M[w.e][w.h];
        for(int i=0;i<P;i++)for(int j=0;j<P;j++)S[i][j]+=D[i][j];
        for(int i=0;i<P;i++){
            for(int j=0;j<=i;j++){
                double z=S[i][j]; for(int k=0;k<j;k++)z-=J[i][k]*J[j][k];
                if(i==j){if(!(z>1e-10))return false;J[i][i]=sqrt(z);logdet+=log(z);}
                else J[i][j]=z/J[j][j];
            }
        }
        // A = M^-1 B. C = B^T A.
        memcpy(A,B,sizeof B);
        for(int i=0;i<P;i++){
            for(int j=0;j<i;j++)for(int k=0;k<R;k++)A[i][k]-=K[i][j]*A[j][k];
            for(int k=0;k<R;k++)A[i][k]/=K[i][i];
        }
        for(int i=P-1;i>=0;i--){
            for(int k=0;k<R;k++)A[i][k]/=K[i][i];
            for(int j=0;j<i;j++)for(int k=0;k<R;k++)A[j][k]-=K[i][j]*A[i][k];
        }
        memset(C,0,sizeof C);
        for(int e=0;e<E;e++)for(int i=0;i<N;i++)if(B[e][i]!=0)
            for(int j=0;j<R;j++)C[i][j]+=B[e][i]*A[e][j];
        for(int i=0;i<N;i++)con+=C[i][i];
        for(int e=0;e<E+NE;e++){
            auto p=e<E?graph->edge[e]:graph->other[e-E];
            cf[e][0]+=C[p.i][p.j]+C[p.j][p.i];
        }
        for(const auto& w:wedges)cf[w.pair][0]+=2*w.sign*M[w.e][w.h];
        for(int e=0;e<E;e++){
            Dm[e]=0; for(int h=0;h<E;h++)Dm[e]+=S[e][h]*m[h];
            cf[e][0]-=2*Dm[e]; con+=M[e][e]+Dm[e]*m[e]+D[e][e]/3; cf[e][1]+=D[e][e]*(2./3);
        }
        for(int f=0;f<F;f++){
            const auto& a=graph->face[f];W[f][3]=0;
            for(int j=0;j<3;j++){
                int k=(j+1)%3;
                W[f][j]=2*D[a.e[j]][a.e[k]]; cf[a.e[(j+2)%3]][0]+=W[f][j];
                W[f][3]+=2*a.sign[j]*B[a.e[j]][a.i[j]];
            }
        }
        return true;
    }
    static void features(double u,double v,double w,double* p){
        double a=1-.5*u*u,b=1-.5*v*v,c=1-.5*w*w;
        p[0]=a*b-c; p[1]=b*c-a; p[2]=c*a-b;
        p[3]=sqrt(max(0.,1-a*a-b*b-c*c+2*a*b*c));
    }
    double cost(int f,const double* z)const{
        const double* w=W[f];
        return w[0]*z[0]+w[1]*z[1]+w[2]*z[2]+w[3]*z[3];
    }
    double face(int f,const double* y)const{
        if(!enabled)return 0;
        double z[4];features(y[0],y[1],y[2],z);return cost(f,z);
    }

    void gradient(double* g,const double gr[][L]){
        fill_n(g,MAX_EXTRA,0.);
        if(!enabled)return;
        double T[N][R]={},gB[P][R]={},gM[P][P]={},gD[P][P]={};
        for(int i=0;i<N;i++)T[i][i]=1;
        for(int e=0;e<E+NE;e++){
            auto p=e<E?graph->edge[e]:graph->other[e-E];
            T[p.i][p.j]=T[p.j][p.i]=gr[e][0];
        }
        // Differential of tr(T B^T M^-1 B). Symmetric gradient entries are assigned as a sum.
        for(int i=0;i<P;i++)for(int j=0;j<N;j++)for(int k=0;k<R;k++)gB[i][k]+=2*A[i][j]*T[j][k];
        for(int e=0;e<E;e++){
            gM[e][e]=1+m[e]*m[e]-2*m[e]*gr[e][0]; gD[e][e]=gM[e][e]+(2./3)*(gr[e][1]-1);
            for(int k=0;k<N;k++)gM[e][e]-=.5*gB[e][k]*A[e][k];
        }
        for(const auto& w:wedges){
            int i=w.e,j=w.h;
            double z=2*w.sign*(gr[w.pair][0]+m[i]*m[j]-m[i]*gr[j][0]-m[j]*gr[i][0]);
            for(int k=0;k<N;k++)z-=gB[i][k]*A[j][k];
            gM[i][j]=z;
        }
        for(int f=0;f<F;f++){
            const auto& a=graph->face[f];
            for(int j=0;j<3;j++)gB[a.e[j]][a.i[j]]+=2*a.sign[j]*gW[f][3];
        }
        for(int f=0;f<F;f++){
            const auto& a=graph->face[f]; for(int j=0;j<3;j++){
                int e=a.e[j],h=a.e[(j+1)%3],k=a.e[(j+2)%3];
                gD[e][h]=2*(gW[f][j]+gr[k][0]+m[e]*m[h]-m[e]*gr[h][0]-m[h]*gr[e][0]);
            }
        }
        for(int which=0;which<2&&barrier>0;which++){
            auto& L=which?J:K;
            double V[P][P]={};
            for(int i=0;i<P;i++){
                V[i][i]=1;
                for(int j=0;j<i;j++)for(int k=0;k<=j;k++)V[i][k]-=L[i][j]*V[j][k];
                for(int k=0;k<=i;k++)V[i][k]/=L[i][i];
            }
            auto entry=[&](int i,int j){double z=0;for(int k=max(i,j);k<P;k++)z+=V[k][i]*V[k][j];return z;};
            for(int e=0;e<E;e++){gM[e][e]-=barrier*entry(e,e);if(which)gD[e][e]-=barrier*entry(e,e);}
            for(const auto& w:wedges){
                int e=w.e,i=w.h;
                gM[e][i]-=2*barrier*entry(e,i)*(which?w.sign:1); if(which){gD[e][i]-=barrier*entry(e,i);gD[i][e]-=barrier*entry(e,i);}
            }
        }
        for(int u=0;u<nv;u++){
            const auto& v=a[u];
            double z=0;
            for(int k=0;k<v.m;k++){
                auto t=v.vals[k];
                z+=(t.kind==2?gD[t.i][t.j]:t.kind?gB[t.i][t.j]:gM[t.i][t.j])*t.c;
            }
            g[u]=z*v.scale;
        }
    }
};
