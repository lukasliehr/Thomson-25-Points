#pragma once
static double setting(const char* x, double alt) { char* p=getenv(x); return p?atof(p):alt; }
constexpr int MAX_EXTRA=F, FEATURES=F;
// Each atom is a consequence of the triangle inequality applied to a sum which vanishes.
struct Lift {
    double logdet=0,barrier=0;
    int nv=F;
    static constexpr int cols=6;
    double W[F][F], gW[F][F], scale[F];
    double M[F][cols], v[F][cols][F], eps[F][F], s[F][F];
    int flags=0;
    void initialize(const Graph& G,istream& input,double* x){
        input>>flags;
        for(auto& row:M)for(auto& t:row)input>>t;
        for(int i=0;i<F;i++){
            int h;
            input>>h>>scale[i];
            scale[i]*=setting("MULT",1.);
            for(int f=0;f<F;f++){
                for(int l=0;l<cols;l++)input>>v[f][l][i];
                input>>eps[f][i]; s[f][i]=(h==f?-1.:1.);
            }
        }
        if(!input)abort();
    }
    bool unpack(const double* x,double cf[][L],double& con){
        con=0;
        for(int f=0;f<F;f++)for(int i=0;i<F;i++)W[f][i]=scale[i]*max(0.,x[i]);
        return true;
    }
    void features(int f,const double* y,const double* a,double* p)const{
        double z[cols];
        for(int j=0;j<3;j++){
            z[j]=a[(j+1)%3]+a[(j+2)%3]-M[f][j]; z[3+j]=.8-y[j]-M[f][3+j];
        }
        for(int i=0;i<F;i++){
            double b=0;
            for(int h=0;h<cols;h++)b+=v[f][h][i]*z[h];
            double d=eps[f][i];
            // Regularized absolute distance, or the quadratic perspective.
            p[i]=s[f][i]*(flags?b*b/d:sqrt(d*d+b*b)-d);
        }
    }
    double cost(int f,const double* z)const{
        double a=0;
        for(int i=0;i<F;i++)a+=W[f][i]*z[i];
        return a;
    }
    double face(int f,const double* y,const double* a)const{
        double z[F];features(f,y,a,z);return cost(f,z);
    }
    void gradient(double* g,const double gr[][L]){
        fill_n(g,F,0.);
        for(int f=0;f<F;f++)for(int i=0;i<F;i++)g[i]+=scale[i]*gW[f][i];
    }
};
