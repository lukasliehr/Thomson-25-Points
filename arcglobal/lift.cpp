// Use the same binary64 ball operations and rectangular product bounds
// as the earlier station verifier. No proposed Gram coefficient is trusted.
#include "../softplus/gram.cpp"

namespace shifted {
constexpr int T=N+K;

static Ball scalar(double v) {
    Ball b(v);
    b.validate();
    return b;
}

static void write(Ball v, int k, double* c, double* r) {
    v.validate();
    c[k]=v.x;
    r[k]=v.e;
}

extern "C" int polynomials(const double* edges,double* C,double* Cr,double* Q,double* Qr){
    try{
        need(std::fegetround()==FE_TONEAREST);
        Lifts t;
        for(int p=0;p<COUNT;++p)t.edge(p,edges+2*p*width);
        auto p=product(t.c,t.d,N,K,4*COUNT);
        t.l.resize(8*COUNT*K);
        t.r.resize(8*COUNT*K);
        auto q=product(t.l,t.r,K,K,8*COUNT);
        for(int i=0;i<N*K;++i)write(p[i],i,C,Cr);
        for(int i=0;i<K;++i)for(int j=0;j<K;++j)
            write((q[i*K+j]+q[j*K+i])*0.5,i*K+j,Q,Qr);
        return 1;
    }catch(...){return 0;}
}

extern "C" int correct(const double *H,const double *radius,
        const double* C,const double* Cr,const double* Q,const double* Qr,
        const double *gamma,const double* guess,double *out,double *errors){
    try{
        need(std::fegetround()==FE_TONEAREST);
        Ball thin=read(radius);
        Ball third(1./3,eps);
        int id[N][N]{},ii[K]{},jj[K]{};
        int h=0;
        for(int i=0;i<N;++i)for(int j=i;j<N;++j,++h){
            ii[h]=i;jj[h]=j;
            id[i][j]=id[j][i]=h;
        }
        auto put=[&](Ball v,int i,int j){
            write(v,i*T+j,out,errors);
            write(v,j*T+i,out,errors);
        };
        auto G=[&](int i,int j){return scalar(gamma[std::max(i,j)*N+std::min(i,j)]);};
        for(int i=0;i<N;++i)for(int j=0;j<N;++j){
            Ball v=read(H);
            if(i>=j)put(v-G(i,j),i,j);
        }
        vector<Ball> delta3(N*K),delta4(K*K);
        for(int i=0;i<N;++i)for(int u=0;u<K;++u){
            int k=i*K+u;
            delta3[k]=Ball(C[k],Cr[k])*thin*0.5-scalar(guess[i*T+N+u]);
        }
        for(int i=0;i<N;++i)for(int u=0;u<K;++u){
            int j=ii[u],k=jj[u];
            Ball v=delta3[i*K+u]+delta3[j*K+id[i][k]]+delta3[k*K+id[i][j]];
            put(scalar(guess[i*T+N+u])+third*v,i,N+u);
        }
        for(int u=0;u<K;++u)for(int v=0;v<=u;++v){
            int i=ii[u],j=jj[u],k=ii[v],l=jj[v],r=u*K+v;
            Ball q=Ball(Q[r],Qr[r])*thin*thin;
            if(k==l)q=q+G(i,j)*0.5;
            if(i==j)q=q+G(k,l)*0.5;
            q=q-scalar(guess[(N+u)*T+N+v]);
            delta4[r]=delta4[v*K+u]=q;
        }
        for(int u=0;u<K;++u)for(int v=0;v<=u;++v){
            int i=ii[u],j=jj[u],k=ii[v],l=jj[v];
            Ball q=delta4[u*K+v]+delta4[id[i][k]*K+id[j][l]]+delta4[id[i][l]*K+id[j][k]];
            put(scalar(guess[(N+u)*T+N+v])+third*q,N+u,N+v);
        }
        return 1;
    }catch(...){return 0;}
}

extern "C" int residual(const double *out,const double *errors,const double *factor){
    try{
        need(std::fegetround()==FE_TONEAREST);
        vector<Ball>L(T*T);
        for(int i=0;i<T*T;++i)L[i]=scalar(factor[i]);
        auto F=product(L,L,T,T,T);
        for(int i=0;i<T;++i){
            double sum=0,diagonal=0;
            for(int j=0;j<T;++j){
                int h=i*T+j;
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
}
