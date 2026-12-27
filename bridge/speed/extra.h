#pragma once
// Included inside speed after the common vertex and box structures.
// Optional prices from bridge/geometry and bridge/stress.
inline D absolute(D t) {
    return {max(0.,max(t.l,-t.h)),t.mag()};
}
inline D positive(D t) {return {max(0.,t.l),max(0.,t.h)};}
inline double norm_bound(D x,D y,D z) {
    double hi=add(add(mul(x.mag(),x.mag()),mul(y.mag(),y.mag())),mul(z.mag(),z.mag()));
    return hi==0 ? 0 : D(hi).root().h;
}
inline D scale_interval(double f,D t) {
    return f>=0 ? D(-mul(-f,t.l),mul(f,t.h)) : D(-mul(-f,t.h),mul(f,t.l));
}
struct Coordinate {
    D u,v,n;
    Coordinate orient(int sign) const {return sign<0 ? Coordinate{u,-v,-n}:*this;}
};

// The positive orientation has v=(b^2-h^2)/(2a). A reflection in
// v,n does not change any norm of its vector second derivatives.
struct Frame {
    Coordinate y;
    double second[3];
    bool ready=false;
    void setup(int i,int j,int k){
        auto side=[](int t){return D(ratio(grid[t],1000).l,ratio(grid[t+1],1000).h);};
        D a=side(i),b=side(j),h=side(k),A=sq(a),B=sq(b),H=sq(h);
        D d=4*B*H-sq(B+H-A)-A*B*H;
        d.l=100;
        for(int p=0;p<8;p++){
            D l=sq(ratio(grid[i+(p&1)],1000));
            D m=sq(ratio(grid[j+((p>>1)&1)],1000));
            D n=sq(ratio(grid[k+(p>>2)],1000));
            d.l=min(d.l,(4*m*n-sq(m+n-l)-l*m*n).l);
        }
        check(d.l>0);
        D r=(4-A).root();
        D u=(2-(B+H)/2)/r,v=(B-H)/(2*a),n=(d/(A*(4-A))).root();
        y={u,v,n};
        D du[]={u*a/(4-A),-b/r,-h/r};
        D dv[]={-v/a,b/a,-h/a};
        D uu[]={u*(4+2*A)/sq(4-A),-r.inv(),-r.inv()};
        D vv[]={2*v/A,a.inv(),-a.inv()};
        for(int t=0;t<3;t++){
            D dn=-(u*du[t]+v*dv[t])/n;
            D nn=-(sq(du[t])+sq(dv[t])+sq(dn)+u*uu[t]+v*vv[t])/n;
            second[t]=norm_bound(uu[t],vv[t],nn);
        }
        ready=true;
    }
};
inline const Frame& frame(int i,int j,int k){
    static Frame data[P][P][P];
    Frame& q=data[i][j][k];
    if(!q.ready)q.setup(i,j,k);
    return q;
}

struct Diagonal {
    double center,chord,r[2][3],c[3],shift[2],p[8];
    struct Section {D direction[3],offset;};
    Section slices[P];
    D cuts[3],half[3];
    bool active=false;
    Section section(D a) const {
        D z=a-center;
        Section s;
        for(int i=0;i<3;i++)s.direction[i]=scale_interval(r[1][i],z);
        s.offset=shift[0]+scale_interval(shift[1],z);
        return s;
    }
    void prepare(){
        for(int i=0;i<3;i++){
            cuts[i]=chord+ratio(i==0?0:i==1?9:-9,100);
            half[i]=cuts[i]*.5;
        }
        for(double x:p)active|=x!=0;
        if(active)for(int i=0;i<P;i++)
            slices[i]=section(D(ratio(grid[i],1000).l,ratio(grid[i+1],1000).h));
    }
    D nonedge(D d) const{
        D t=(p[1]-p[0])*d;
        for(int j=0;j<3;j++)
            t=t-p[2+2*j]*sq(positive(d-cuts[j]))-p[3+2*j]*sq(positive(cuts[j]-d));
        return t;
    }
    double nonedge_K() const{
        double k=0;
        for(int j=0;j<3;j++)k=add(k,max(p[2+2*j],p[3+2*j]));
        return k;
    }
    // Same expression for a box or a vertex. 'slope' asks for
    // a Lipschitz bound in the three coordinates, holding a fixed.
    template<bool slope> double cost(const Section& s,int sign,Coordinate Y) const{
        D x=Y.u-r[0][0]-s.direction[0];
        D y=Y.v-r[0][1]-s.direction[1];
        D n=Y.n-r[0][2]-s.direction[2];
        double B=norm_bound(x,y,n);
        D dot=scale_interval(c[0],Y.u)+scale_interval(c[1],Y.v)+scale_interval(c[2],Y.n);
        double A=sign<0?-dot.h:dot.l;
        double offset=sign<0?-s.offset.l:s.offset.h;
        double value=slope?add(p[0],p[1]):fma_u(-p[1],A,mul(p[0],B));
        for(int j=0;j<3;j++){
            D m=half[j];
            double u=max(0.,add(B,-m.l)),v=max(0.,add(add(m.h,offset),-A));
            value=fma_u(p[2+2*j],slope?4*u:2*mul(u,u),value);
            value=fma_u(p[3+2*j],slope?4*v:2*mul(v,v),value);
        }
        return value;
    }
};

struct Angular {
    double offset,s[3],b[3],d[3];
    bool negative;
};
struct Extra {
    Diagonal diag[E]{};
    vector<int> opposite[300];
    vector<Angular> lines[F];
    double knots[E]{};
    const Face *f;
    int index,negatives;
    double angle[3][3],bend[3];
    vector<D> args;

    void start(const Face& face,int h){
        f=&face; index=h; negatives=0;args.clear();
        for(int j=0;j<3;j++){
            angle[j][0]=angle[j][1]=angle[j][2]=bend[j]=0;
            for(const auto& row:lines[h]){
                angle[j][0]=add(angle[j][0],abs(row.s[j]));
                for(int k=1;k<3;k++)
                    angle[j][k]=add(angle[j][k],abs(row.s[(j+k)%3]-row.s[j]));
                bend[j]=add(bend[j],abs(row.d[j]));
            }
        }
        for(const auto& row:lines[h])negatives+=row.negative;
    }

    // Upper bounds for additive contributions to -f_ii, in physical
    // lengths. The nonsmooth interior knots are handled separately.
    void curvature(const Shape& z,int i,int j,int k,double *out) const{
        int q[]={i,j,k};
        for(int p=0;p<3;p++){
            out[p]=0;
            for(int t=0;t<3;t++)out[p]=fma_u(angle[p][t],z.coeff[p][t].mag(),out[p]);
        }
        for(int p=0;p<3;p++){
            const Diagonal &h=diag[f->e[p]];
            if(!h.active)continue;
            int sign=-f->sign[p];
            const Frame &g=frame(q[p],q[(p+1)%3],q[(p+2)%3]);
            double c=h.cost<true>(h.slices[q[p]],sign,g.y.orient(sign));
            for(int t=0;t<3;t++){
                int m=(p+t)%3;
                out[m]=fma_u(c,g.second[t],out[m]);
            }
        }
    }

    void cusps(const Cube& a,double *w) const {
        for(int p=0;p<3;p++)if(bend[p]){
            double k=knots[f->e[p]];
            int l=a.y[p][0].code,r=a.y[p][1].code;
            if(ratio(l,1000*Unit).l<k && k<ratio(r,1000*Unit).h)
                w[p]=fma_u(bend[p],ratio(r-l,2000*Unit).h,w[p]);
        }
    }

    double vertex(const Vertex& g,Value& v){
        const auto& r=g.length;
        D k[3];
        for(int i=0;i<3;i++){
            k[i]=absolute(r[i]-knots[f->e[i]]);
        }
        for(int i=0;i<3;i++){
            const Diagonal& h=diag[f->e[i]];
            if(!h.active)continue;
            int sign=-f->sign[i];
            Coordinate y{g.u[i],g.v[i],g.n[i]};
            v.f=add(v.f,h.cost<false>(h.section(r[i]),sign,y.orient(sign)));
        }
        double penalty=0;
        v.index=args.size();
        for(const Angular& row:lines[index]){
            D x=row.offset;
            for(int i=0;i<3;i++){
                if(row.s[i])x=x+scale_interval(row.s[i],g.angle[i]);
                if(row.b[i])x=x+scale_interval(row.b[i],r[i]);
                if(row.d[i])x=x+scale_interval(row.d[i],k[i]);
            }
            if(row.negative){
                args.push_back(x);
                penalty=add(penalty,-absolute(x).l);
            }else v.f=add(v.f,x.mag());
        }
        return add(v.f,penalty);
    }

    // Replace each -|z| by d*z, with any one d in [-1,1] per box.
    // The trial slope is found from the highest corner and its rivals.
    void support(const Cube& a,double *v) const{
        for(int k=0;k<negatives;k++){
            int t=int(max_element(v,v+8)-v);
            double s=args[a.value[t].index+k].l;
            double d=s<0?1.:-1.;
            for(int j=0;j<8;j++){
                double r=args[a.value[j].index+k].l;
                if(s<0 && r>=0)d=min(d,(v[t]-v[j])/(r-s));
                if(s>=0 && r<0)d=max(d,(v[j]-v[t])/(s-r));
            }
            check(d>=-1&&d<=1);
            for(int j=0;j<8;j++){
                D y=args[a.value[j].index+k];
                v[j]=fma_u(d,d>=0?y.h:y.l,v[j]);
            }
        }
    }
    double nonedge(int e,const Harmonics& h,int lo,int hi,double eps,int& arg,uint64_t &visits) const{
        if(opposite[e].empty())return speed::nonedge(h,lo,hi,eps,arg,&visits);
        double best=-1e100,bound=best;
        double price=0;
        for(int j:opposite[e])price=add(price,diag[j].nonedge_K());
        for(int u;lo<hi;lo=u){
            u=min(hi,lo+50);
            const Basis& b=polynomial_basis(lo,u);
            D y[T+1]; pair_poly(h,b,y);
            Poly q; q.set(y);
            auto at=[&](int t){
                D r=ratio(lo*Unit+(u-lo)*t,1000*Unit);
                double v=q.at(t);
                for(int j:opposite[e])v=add(v,diag[j].nonedge(r).h);
                return v;
            };
            auto visit=[&](auto &visit,int a,int b,double l,double r,double K)->void{
                ++visits;
                double t=arc(l,r,K);
                if(max(l,r)>best){best=max(l,r);arg=lo*Unit+(l>=r?a:b)*(u-lo);}
                if(b-a==1 || t<=best+eps){bound=max(bound,t);return;}
                int m=(a+b)/2; double v=at(m);
                visit(visit,a,m,l,v,mul(.25,K));
                visit(visit,m,b,v,r,mul(.25,K));
            };
            double K=max(0.,fma_u(sq(b.h).h,price,q.K));
            visit(visit,0,Unit,at(0),at(Unit),K);
        }
        return bound;
    }
};
