// Included after the Taylor model arithmetic from wide/remainder.cpp.
struct Pair { double b, db, al[22], rho2, sep2; };
struct Out { T h,g1,g2; };
static Out eval(const Pair& P, const T* w) {
    // Coordinates x+iy=u_j-u_i, v+i t=u_j+u_i.
    const T& x=w[0]; const T& y=w[1]; const T& v=w[2]; const T& t=w[3];
    T xx=sq(x),yy=sq(y),vv=sq(v),tt=sq(t),B=con(P.b); B.r=P.db;
    T a=B*x,z=B*y,C=.25*(vv-tt-xx+yy),D=.5*(v*t-x*y);
    T s=.5*(xx+yy+vv+tt),g4=sq(C)+sq(D),m2=sq(a)+sq(z)+2*C,m3=2*(a*C+z*D);
    T m=con(1)+2*a+m2+m3+g4,G=con(1)+s+g4;
    Out out;out.g1=con(P.rho2)-s;out.g2=m-P.sep2*G;
    if(upper(out.g1)<0 || upper(out.g2)<0) {out.h=con(1);return out;}
    const double *q=P.al;
    T h=con(q[0])+q[1]*x+q[2]*xx+q[3]*yy+q[4]*vv+q[5]*tt;
    h=h+x*(q[6]*xx+q[7]*yy+q[8]*vv+q[9]*tt)+y*v*(q[10]*t);
    h=h+xx*(q[11]*xx+q[12]*yy+q[17]*vv+q[18]*tt)+yy*(q[13]*yy+q[19]*vv+q[20]*tt);
    h=h+vv*(q[14]*vv+q[15]*tt)+tt*(q[16]*tt)+x*y*(q[21]*(v*t));
    T im=inv(m),ig=inv(G);
    if(broken){out.h=con(0);return out;}
    T E=root(G*im);if(broken){out.h=con(0);return out;}
    T Phi=E*(con(1)-.1*((2*s+4*g4)*ig-(2*a+2*m2+3*m3+4*g4)*im));
    out.h=Phi-h;
    return out;
}
static long boxes;
static int deepest;
struct Box { double lo[4], hi[4]; int depth; };
static bool prove(const Pair& P, Box box, long limit) {
    std::vector<Box> stack{box};
    while (!stack.empty()) {
        Box B = stack.back();
        stack.pop_back();
        auto fail = [&]() {
            for(int k=0;k<4;k++) std::fprintf(stderr,"%.17g ",.5*(B.lo[k]+B.hi[k]));
            return false;
        };
        if (++boxes > limit || B.depth > 150) return fail();
        deepest = std::max(deepest, B.depth);
        T v[4];
        int id[4];
        for (int k = 0; k < 4; k++) {
            double mid = .5 * (B.lo[k] + B.hi[k]), rad = UP * std::max(B.hi[k] - mid, mid - B.lo[k]);
            v[k] = con(mid);
            int i = 1;
            while (ex[i][k] != 1) i++;
            v[k].c[i] = rad;
            id[k] = i;
        }
        broken = false;
        Out o = eval(P, v);
        if (upper(o.g1) < 0 || upper(o.g2) < 0) continue;
        double w[4] = {};
        if (!broken) {
            if (lower(o.h) > 0) continue;
            // Each chosen multiplier is itself an exact nonnegative binary number.
            auto dot = [&](const T& x, const T& y) {
                double s = 0;
                for (int i : id) s += x.c[i] * y.c[i];
                return s;
            };
            double a11 = dot(o.g1,o.g1), a22 = dot(o.g2,o.g2), a12 = dot(o.g1,o.g2);
            double b1 = dot(o.h,o.g1), b2 = dot(o.h,o.g2);
            bool n1 = lower(o.g1) < 0 || o.g1.c[0] < 3 * std::sqrt(a11);
            bool n2 = lower(o.g2) < 0 || o.g2.c[0] < 3 * std::sqrt(a22);
            if (n1 && b1 > 0 && a11 > 0 && lower(o.h - b1/a11 * o.g1) > 0) continue;
            if (n2 && b2 > 0 && a22 > 0 && lower(o.h - b2/a22 * o.g2) > 0) continue;
            double D = a11*a22 - a12*a12;
            if (n1 && n2 && D > 1e-9*a11*a22) {
                double k1 = (b1*a22 - b2*a12)/D, k2 = (b2*a11 - b1*a12)/D;
                if (k1 > 0 && k2 > 0 && lower(o.h - k1*o.g1 - k2*o.g2) > 0) continue;
            }
            if (upper(o.h) < 0 && lower(o.g1) > 0 && lower(o.g2) > 0) return fail();
            for (int i = 1; i < N; i++) for (int j = 0; j < 4; j++) w[j] += std::fabs(o.h.c[i]) * ex[i][j];
        }
        int j = 0;
        double best = -1;
        for (int k = 0; k < 4; k++) {
            double g = (broken ? 0 : w[k]) + (broken || o.h.r > .3*w[k] ?
                       (B.hi[k]-B.lo[k])*(broken ? 1 : o.h.r) : 0);
            if (g > best) { best = g; j = k; }
        }
        double mid = .5 * (B.lo[j] + B.hi[j]);
        Box x = B, z = B;
        x.hi[j] = z.lo[j] = mid;
        x.depth = z.depth = B.depth + 1;
        stack.push_back(x);
        stack.push_back(z);
    }
    return true;
}
int main(int argc, char** argv) {
    if (FLT_EVAL_METHOD != 0 || std::fegetround() != FE_TONEAREST) return 2;
    setup();
    long limit = argc > 1 ? atol(argv[1]) : 100000000;
    char name[64];
    double bl,bh;
    Pair P;
    int bad = 0;
    while (scanf("%63s %lf %lf %lf %lf", name, &bl, &bh, &P.rho2, &P.sep2) == 5) {
        for (double& c : P.al) if (scanf("%lf", &c) != 1 || !(std::abs(c)<10000)) return 3;
        if (!(bl > 0 && bl <= bh && bh < 5 && P.rho2 > 0 && P.rho2 < .25 && P.sep2 > 0 && P.sep2 < 2)) return 4;
        P.b = .5*(bl+bh);
        P.db = 2*(bh-bl)+1e-15*bh;
        boxes = 0;
        deepest = 0;
        // Negating the sum and conjugating both complex coordinates leave all three tests unchanged.
        double lm = 1.415 * (std::sqrt(P.rho2) * UP);
        Box box{{-lm,0,0,-lm},{lm,lm,lm,lm},0};
        bool ok = prove(P,box,limit);
        printf("%s %s %ld %d\n",name,ok?"VERIFIED":"FAILED",boxes,deepest);
        fflush(stdout);
        bad += !ok;
    }
    return bad ? 1 : 0;
}
