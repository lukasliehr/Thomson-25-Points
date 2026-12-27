// Ball arithmetic for the lifted third and fourth degree forms.
// Compile without fast-math and with IEEE binary64 evaluation.
#include <algorithm>
#include <array>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <limits>
#include <vector>

using std::abs;
using std::vector;
constexpr int N=47, K=N*(N+1)/2, COUNT=300;
static_assert(std::numeric_limits<double>::is_iec559 && DBL_MANT_DIG==53 && FLT_EVAL_METHOD==0);
constexpr double eps=0x1p-50, tiny=0x1p-950, inflate=1.0+0x1p-44;
struct Failed {};
static void need(bool q){if(!q)throw Failed{};}

struct Ball {
    double x=0, e=0;
    Ball()=default;
    Ball(double x_, double e_=0):x(x_),e(e_){}
    void validate() const {
        need(abs(x)<0x1p100 && e>=0 && e<1);
    }
};
static Ball operator+(Ball a,Ball b){
    double x=a.x+b.x;
    return {x,inflate*(a.e+b.e+eps*abs(x)+tiny)};
}
static Ball operator-(Ball a){return {-a.x,a.e};}
static Ball operator-(Ball a,Ball b){return a+(-b);}
static Ball operator*(Ball a,Ball b){
    double x=a.x*b.x;
    return {x,inflate*(a.e*abs(b.x)+(abs(a.x)+a.e)*b.e+eps*abs(x)+tiny)};
}
constexpr int width=8*N+8;
static Ball read(const double *&r){
    Ball x(r[0],r[1]);r+=2;
    x.validate();
    return x;
}

// Keep one bound per dot-product vector. All instances have <=2500 terms.
struct VectorBounds {
    double sum=0, mx=0, rad=0;
    void add(Ball x){
        x.validate();
        sum+=abs(x.x);
        mx=std::max(mx,abs(x.x));
        rad=std::max(rad,x.e);
    }
    double error(VectorBounds b) const {
        double product=std::min(sum*b.mx,mx*b.sum);
        return (1+0x1p-36)*(sum*b.rad+rad*b.sum+2500*rad*b.rad+0x1p-39*product+0x1p-800);
    }
};

// The rows of the two operands are rank-one contributions. For each
// result entry, form the serial dot product in binary64.
static vector<Ball> product(const vector<Ball>& A,const vector<Ball>& B,int m,int n,int r){
    need(r>0 && r<=2500 && A.size()==size_t(m*r) && B.size()==size_t(n*r));
    vector<double> x(A.size()),y(B.size()),z(m*n);
    vector<VectorBounds> u(m),v(n);
    for(int k=0;k<r;++k){
        for(int i=0;i<m;++i){
            u[i].add(A[k*m+i]);
            x[k*m+i]=A[k*m+i].x;
        }
        for(int j=0;j<n;++j){
            v[j].add(B[k*n+j]);
            y[k*n+j]=B[k*n+j].x;
        }
    }
    constexpr int W=64;
    for(int j=0;j<n;j+=W){
        int w=std::min(W,n-j);
        for(int i=0;i<m;i+=4){
            alignas(64) double t[4][W]={};
            for(int k=0;k<r;++k){
                const double *q=&y[k*n+j];
                for(int l=0;l<4 && i+l<m;++l){
                    double h=x[k*m+i+l];
                    for(int f=0;f<w;++f){
#ifdef __FMA__
                        t[l][f]=std::fma(h,q[f],t[l][f]);
#else
                        t[l][f]+=h*q[f];
#endif
                    }
                }
            }
            for(int l=0;l<4 && i+l<m;++l)
                for(int f=0;f<w;++f)
                    z[(i+l)*n+j+f]=t[l][f];
        }
    }
    vector<Ball> out(m*n);
    for(int i=0;i<m;++i)for(int j=0;j<n;++j){
        out[i*n+j]=Ball(z[i*n+j],u[i].error(v[j]));
        out[i*n+j].validate();
    }
    return out;
}

struct Linear {
    Ball a[N];
    Ball operator()(int i) const {return a[i];}
};
static Ball sym(const Linear& x,const Linear& y,int i,int j){
    return (x(i)*y(j)+x(j)*y(i))*0.5;
}
struct Lifts{
    int id[N][N]{},ii[K]{},jj[K]{};
    vector<Ball> l,r,c,d;
    Lifts():l((8*COUNT+N)*K),r(l.size()),c(4*COUNT*N),d(4*COUNT*K){
        int h=0;
        for(int i=0;i<N;++i)for(int j=i;j<N;++j,++h){
            ii[h]=i;jj[h]=j;
            id[i][j]=id[j][i]=h;
        }
    }
    void edge(int p,const double *ptr){
        // Eight linear forms in the order Re/Im zi, Re/Im zj, Re/Im A, n, m.
        Linear Z[8];
        for(auto& row:Z)for(auto& x:row.a)x=read(ptr);
        const auto &[xi,yi,xj,yj,a,b,n,m]=Z;
        Ball wi=read(ptr),wj=read(ptr),di=read(ptr),dj=read(ptr);
        Ball en=read(ptr),a0=read(ptr),b0=read(ptr),d0=read(ptr);
        Ball w3=en*Ball(0.4,eps),w4=en*Ball(0.2,eps);
        for(int i=0;i<N;++i){
            c[(4*p)*N+i]=w3*m(i);
            c[(4*p+1)*N+i]=w3*n(i);
            c[(4*p+2)*N+i]=w3*a(i);
            c[(4*p+3)*N+i]=w3*b(i);
        }
        for(int h=0;h<K;++h){
            int i=ii[h],j=jj[h];
            Ball si=(xi(i)*xi(j)+yi(i)*yi(j))*wi;
            Ball sj=(xj(i)*xj(j)+yj(i)*yj(j))*wj;
            Ball Y=(si+sj)*0.5,T=(si-sj)*0.5;
            Ball u=sym(xi,xj,i,j)-sym(yi,yj,i,j);
            Ball v=sym(xi,yj,i,j)+sym(yi,xj,i,j);
            Ball C=u*di-v*dj,D=u*dj+v*di;
            Ball A2=a(i)*a(j),Z2=A2+b(i)*b(j),M2=m(i)*m(j);
            Ball H=Z2+2*C,P2=(3*A2-H)*0.5,N2=Y-0.5*M2;
            Ball AN=sym(a,n,i,j);
            d[(4*p)*K+h]=-T;
            d[(4*p+1)*K+h]=0.5*M2+P2;
            d[(4*p+2)*K+h]=-N2-C+1.5*H-2.5*A2;
            d[(4*p+3)*K+h]=-D;
            auto add=[&](int k,Ball left,Ball right){
                int f=(8*p+k)*K+h;
                l[f]=left;
                r[f]=right;
            };
            add(0,T,w4*(sym(n,m,i,j)+sym(a,m,i,j)-0.5*T));
            add(1,M2,w4*(0.5*Y-0.5*n(i)*n(j)-0.125*M2-0.5*AN-0.5*P2));
            add(2,Y,w4*P2-en*d0*Y);
            add(3,C,w4*(-0.5*C-AN+3*A2));
            add(4,D,w4*(-0.5*D-sym(b,n,i,j)+3*sym(a,b,i,j)));
            add(5,H,w4*(0.375*H-3.75*A2+1.5*AN));
            add(6,A2,w4*(4.375*A2-2.5*AN));
            add(7,Z2,-en*(a0*Z2+b0*Y));
        }
    }

    void form(const double *splits,const double *factors,double *out,double *errors){
        vector<Ball> C=product(c,d,N,K,4*COUNT);
        for(int i=0;i<N;++i){
            Ball u=read(factors);
            for(int h=0;h<K;++h){
                int j=ii[h],k=jj[h];
                Ball entry=(C[i*K+h]+C[j*K+id[i][k]]+C[k*K+id[i][j]])*read(splits);
                int f=(8*COUNT+i)*K+h;
                l[f]=entry;
                r[f]=-u*entry;
            }
        }
        vector<Ball> B=product(l,r,K,K,8*COUNT+N);
        for(int i=0;i<K;++i)
            for(int j=0;j<i;++j){
                Ball h=(B[i*K+j]+B[j*K+i])*0.5;
                B[i*K+j]=B[j*K+i]=h;
            }
        Ball weight=read(factors);
        for(int h=0;h<K;++h){
            Ball offset=read(factors);
            int i=ii[h],j=jj[h];
            for(int g=0;g<=h;++g){
                int k=ii[g],m=jj[g];
                Ball f=B[h*K+g]+B[id[i][k]*K+id[j][m]]+B[id[i][m]*K+id[j][k]];
                if((i<2)+(j<2)+(k<2)+(m<2)==2)
                    f=f*((i<2 && j>=2)?weight:1-2*weight);
                else f=f*Ball(1./3,eps);
                if(h==g)f=f+offset;
                f.validate();
                out[h*K+g]=out[g*K+h]=f.x;
                errors[h*K+g]=errors[g*K+h]=f.e;
            }
        }
    }
};

extern "C" int form(const double* edges,const double* splits,const double* factors,
                    double* out,double* errors){
    try{
        need(std::fegetround()==FE_TONEAREST);
        Lifts lifts;
        for(int i=0;i<COUNT;++i)lifts.edge(i,edges+2*i*width);
        lifts.form(splits,factors,out,errors);
        return 1;
    }catch(...){return 0;}
}

extern "C" int verify(const double* out,const double* errors,const double* factor){
    try{
        need(std::fegetround()==FE_TONEAREST);
        vector<Ball> L(K*K);
        for(int i=0;i<K;++i)for(int j=0;j<K;++j)L[i*K+j]=Ball(factor[i*K+j]);
        auto F=product(L,L,K,K,K);
        for(int i=0;i<K;++i){
            double sum=0,diagonal=0;
            for(int j=0;j<K;++j){
                int h=i*K+j;
                Ball v=Ball(out[h],errors[h])-F[h];
                v.validate();
                if(i==j)diagonal=v.x-v.e;
                else sum+=abs(v.x)+v.e;
            }
            need(diagonal>(1+0x1p-36)*sum+0x1p-900);
        }
        return 1;
    }catch(...){return 0;}
}
