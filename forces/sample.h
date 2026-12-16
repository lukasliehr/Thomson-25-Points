namespace cert {
// A certified upper bound on the best score of this fixed graph witness
// if all stationary terms are omitted. Each test may use its own sample.
static I without_force_upper(std::istream &in,const Graph &g,const Witness &w,const Range B[300]){
    I total;
    for(int i=0;i<25;i++){
        total=total+twopi()*fixed(w.lam[i]);
        for(int l=0;l<LMAX;l++)for(int k=0;k<RANKMAX;k++)
            total=total-sq(fixed(w.y[l][i][k]))/2;
    }
    auto sample=[&](int e){
        Z v=readint(in,22);
        check(v>=1000LL*B[e].lo&&v<=1000LL*B[e].hi);
        return I(div_lo(Wide(v)*U,1000000),-div_lo(-Wide(v)*U,1000000));
    };
    auto price=[&](int e,I r){
        auto [i,j,dist]=e<E?g.edge[e]:g.other[e-E];
        I t=1-sq(r)/2,a=1,b=t,y=-r.inv();
        for(int l=1;l<=LMAX;l++){
            I h;
            for(int k=0;k<RANKMAX;k++)h=h+fixed(w.y[l-1][i][k])*fixed(w.y[l-1][j][k]);
            y=y+h*b;
            I u=((2*l+1)*t*b-l*a)/(l+1);
            a=b;b=u;
        }
        return y;
    };
    for(auto &face:g.face){
        I x[3];
        for(int k=0;k<3;k++)x[k]=sample(face.e[k]);
        I a=sq(x[0]),b=sq(x[1]),c=sq(x[2]);
        check((sq(rat(607,1000))*(4*a*b-sq(a+b-c))-a*b*c).a>=0);
        for(int k=0;k<3;k++){
            I r=x[k],u=x[(k+1)%3],v=x[(k+2)%3];
            I s=asin_center((sq(u)+sq(v)-sq(r))/(u*v*(4-sq(r)).sqrt()));
            int e=face.e[k];
            auto &m=w.edge[e];
            I lin=fixed(w.lam[face.i[(k+1)%3]])+fixed(w.lam[face.i[(k+2)%3]])+fixed(m[0]);
            lin=lin+5*(fixed(m[1])*pos(r-rat(83,100))+fixed(m[2])*pos(r-1));
            I z=r-rat(3,4);
            total=total-price(e,r)/2-lin*s-face.sign[k]*z*(fixed(m[3])+fixed(m[4])*z);
        }
    }
    for(int e=69;e<300;e++)total=total-price(e,sample(e));
    return total;
}
}
