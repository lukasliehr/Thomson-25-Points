// Directed arithmetic for the modified objective E + beta * count.
#include "../cells/bounds.h"

namespace cert {
struct CountPoly : Poly {
    I beta, cut;
    std::pair<I,I> eval(const Basis& b, const Segment& s) const {
        auto [q,dq] = Poly::eval(b,s);
        if (s.m.b < cut.a) {
            q = q - beta;
            if (s.d.b >= cut.a) {
                // In the normalized side parameter the jump from the center
                // has secant slope between 0 and beta*h/(cut-midpoint).
                I slope = (4096*s.h*beta) / (4096*(cut-s.m));
                dq = dq + I(0,slope.b);
            }
        }
        // Otherwise dropping the nonpositive indicator on the whole
        // segment is an upper comparison with the old smooth function.
        return {q,dq};
    }
};
}

#define Poly CountPoly
#include "../consistency/proof.h"
#undef Poly

using namespace cert;

Z bound(curve::Verifier& v, const Graph& g, const curve::Input& x,
        int threshold, int scale, int tolerance) {
    check((580 < threshold && threshold < 925) || (1750 < threshold && threshold < 2000));
    check(0 < scale && scale <= 100 && 0 < tolerance && tolerance <= 500);
    I beta=rat(scale,1000), cut=rat(threshold,1000);
    Z eps=cert::U*tolerance/1000000;
    CountPoly p[300];
    I total, lambda[N];
    for(int i=0;i<N;i++) {
        lambda[i]=curve::read(x.lambda[i]);
        total=total+twopi()*lambda[i];
        for(auto& block:x.y)for(auto value:block[i])total=total-sq(curve::read(value))/2;
    }
    for(int e=0;e<300;e++) {
        auto [i,j,d]=e<E?g.edge[e]:g.other[e-E];
        for(int l=0;l<13;l++) {
            Wide raw=0;
            for(int k=0;k<16;k++)raw+=Wide(x.y[l][i][k])*x.y[l][j][k];
            constexpr Z den=1<<(2*curve::scale-cert::B);
            p[e].h[l]=I(div_lo(raw,den),-div_lo(-raw,den));
        }
        if(e<E) {
            if(threshold<925){p[e].beta=beta;p[e].cut=cut;}
            continue;
        }
        constexpr int limits[]={0,0,925,1200,1500,1750};
        int lo=limits[std::min(d,5)];
        auto upper=[&](int a,int b) {
            return v.orig.nonedge(v.orig.pool({a,b}),p[e],eps/200);
        };
        Z price;
        if(threshold<925)price=upper(lo,2000);
        else price=std::max(upper(lo,threshold),upper(threshold,2000)-beta.a);
        total=total-point(price);
    }
    auto& t=v.orig.pool({580,1175});
    Dyad *domains[3]={&t,&t,&t};
    for(auto& f:g.face) {
        const CountPoly *polys[3];
        curve::Rates m[3];
        for(int j=0;j<3;j++){
            int e=f.e[j];
            polys[j]=p+e;
            m[j].setup(x.edge[e],lambda[f.i[(j+1)%3]]+lambda[f.i[(j+2)%3]],f.sign[j]);
        }
        total=total-point(v.face(domains,polys,m,eps,true));
    }
    return total.a;
}

int main() {
    curve::Verifier v;
    int index, threshold, beta, eps;
    std::string word;
    while(std::cin>>index>>word>>threshold>>beta>>eps) {
        Graph g;
        check(g.parse(word));
        curve::Input x;
        check(std::cin.get()=='\n' && bool(std::cin.read((char*)&x,sizeof x)));
        uint64_t visits=v.orig.visits, pairs=v.orig.univ;
        Z result=bound(v,g,x,threshold,beta,eps);
        std::cout<<index<<" "<<threshold<<" "<<beta<<" "<<eps<<" "<<result
                 <<" "<<v.orig.visits-visits<<" "<<v.orig.univ-pairs<<std::endl;
    }
    check(std::cin.eof());
}
