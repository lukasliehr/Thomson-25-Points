#pragma once
static double setting(const char* x, double alt) { char* p=getenv(x); return p?atof(p):alt; }
constexpr int MAX_EXTRA=F*(N+E), FEATURES=6;
// Free coefficients of all 94 closure equalities for each of the 46 atoms.
// Each face has exactly six active rows of the equality matrix.
struct Lift {
    double logdet=0,barrier=0;
    int nv=MAX_EXTRA;
    static constexpr int cols=6, width=48;
    double M[F][cols], v[F][cols][width], eps[F][width], s[F][width], base[F][cols][width];
    double acc[F][cols][width], st[F][cols];
    int row[F][cols];
    void initialize(const Graph& G,istream& input,double* x){
        int flag;input>>flag;
        if(flag)abort();
        for(auto& k:M)for(auto& t:k)input>>t;
        for(int i=0;i<F;i++){
            int h;double scale;
            input>>h>>scale;
            for(int f=0;f<F;f++){
                for(int l=0;l<cols;l++)input>>base[f][l][i];
                input>>eps[f][i]; s[f][i]=(h==f?-1.:1.);
            }
        }
        for(int i=0;i<F;i++){
            double mult;
            input>>mult;
            for(int f=0;f<F;f++){
                for(int l=0;l<cols;l++)base[f][l][i]*=mult;
                eps[f][i]=std::max(1e-4,mult)*eps[f][i];
            }
        }
        for(int f=0;f<F;f++)for(int j=0;j<3;j++){
            auto& a=G.face[f];row[f][j]=a.i[j];row[f][j+3]=N+a.e[j];
            st[f][j]=setting("ANGLES",.00045);
            st[f][j+3]=-a.sign[j]*setting("SIDES",.002);
        }
        if(!input)abort();
    }
    bool unpack(const double* x,double cf[][L],double& con){
        con=0;
        for(int f=0;f<F;f++)for(int k=0;k<cols;k++)for(int i=0;i<F;i++){
            v[f][k][i]=base[f][k][i]+st[f][k]*x[F*row[f][k]+i];
            acc[f][k][i]=0;
        }
        return true;
    }
    void features(int f,const double* y,const double* a,double* p)const{
        for(int j=0;j<3;j++){
            p[j]=a[(j+1)%3]+a[(j+2)%3]-M[f][j]; p[3+j]=.8-y[j]-M[f][3+j];
        }
    }
    double cost(int f,const double* z)const{
        double a=0;
        const auto& c=v[f];
        for(int i=0;i<F;i++){
            double t=c[0][i]*z[0]+c[1][i]*z[1]+c[2][i]*z[2]+c[3][i]*z[3]+c[4][i]*z[4]+c[5][i]*z[5];
            double d=eps[f][i];
            a+=s[f][i]*(sqrt(d*d+t*t)-d);
        }
        return a;
    }
    void back(int f,const double* z,double w){
        const auto& c=v[f];
        for(int i=0;i<F;i++){
            double t=c[0][i]*z[0]+c[1][i]*z[1]+c[2][i]*z[2]+c[3][i]*z[3]+c[4][i]*z[4]+c[5][i]*z[5];
            double d=eps[f][i];
            double grad=w*s[f][i]*t/sqrt(d*d+t*t);
            for(int k=0;k<cols;k++)acc[f][k][i]+=grad*z[k];
        }
    }
    double face(int f,const double* y,const double* a)const{
        double z[cols];features(f,y,a,z);return cost(f,z);
    }
    void gradient(double* g,const double gr[][L]){
        fill_n(g,MAX_EXTRA,0.);
        for(int f=0;f<F;f++)for(int k=0;k<cols;k++)for(int i=0;i<F;i++)g[F*row[f][k]+i]+=st[f][k]*acc[f][k][i];
    }
};
