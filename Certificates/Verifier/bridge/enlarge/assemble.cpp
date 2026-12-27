#include "../../wide/certify.cpp"
namespace wide {
extern "C" int cartesian(const double* edges, const double* coeff,
                         double* C, double* Cr, double* Q, double* Qr) {
    try {
        need(std::fegetround()==FE_TONEAREST);
        vector<Ball> F(2*COUNT*N), H(2*COUNT*K);
        vector<Ball> S(5*COUNT*K), T0(5*COUNT*K);
        for (int p=0; p<COUNT; ++p) {
            const double* ptr = edges + 2*p*width;
            Linear z[8], x,y,v,t;
            for (auto& f:z) for (auto& a:f.a) a=read(ptr);
            for (int i=0;i<4;i++)read(ptr);
            Ball en=read(ptr), c[22];
            for (int i=0;i<22;i++) c[i]=en*scalar(coeff[p*22+i]);
            for (int i=0;i<N;i++) {
                x.a[i]=z[2](i)-z[0](i);
                y.a[i]=z[3](i)-z[1](i);
                v.a[i]=z[2](i)+z[0](i);
                t.a[i]=z[3](i)+z[1](i);
                F[(2*p)*N+i]=x(i);
                F[(2*p+1)*N+i]=y(i);
            }
            int h=0;
            for (int i=0;i<N;i++) for (int j=i;j<N;j++,h++) {
                Ball X=x(i)*x(j), Y=y(i)*y(j), V=v(i)*v(j), T=t(i)*t(j);
                Ball XY=sym(x,y,i,j), VT=sym(v,t,i,j);
                H[(2*p)*K+h]=c[6]*X+c[7]*Y+c[8]*V+c[9]*T;
                H[(2*p+1)*K+h]=c[10]*VT;
                auto add=[&](int k, Ball a, Ball b){
                    S[(5*p+k)*K+h]=a; T0[(5*p+k)*K+h]=b;
                };
                add(0,X,c[11]*X+c[12]*Y+c[17]*V+c[18]*T);
                add(1,Y,c[13]*Y+c[19]*V+c[20]*T);
                add(2,V,c[14]*V+c[15]*T);
                add(3,T,c[16]*T);
                add(4,XY,c[21]*VT);
            }
        }
        auto f=product(F,H,N,K,2*COUNT);
        auto q=product(S,T0,K,K,5*COUNT);
        for (int i=0;i<N*K;i++)write(f[i],i,C,Cr);
        for (int i=0;i<K;i++) for(int j=0;j<K;j++)
            write((q[i*K+j]+q[j*K+i])*.5,i*K+j,Q,Qr);
        return 1;
    } catch (...) {return 0;}
}
}
