// Verified remainder majorants of the pair functions at a reference, by cubic Taylor models.
// For u=(u_i,u_j) in C^2 put A=b(u_j-u_i), B=u_i u_j, y=(|u_i|^2+|u_j|^2)/2 and E=sqrt(G/m) with
// m=|1+A+B|^2, G=(1+y)^2-t^2=1+2y+|u_i|^2|u_j|^2. Let T4 be the terms of weight at most four of Phi=E-(1/5)(Euler derivative of E).
// The program proves Phi >= T4-alpha for |u|<=rho whenever m>=R0^2 G, where alpha is a quartic form with twelve given coefficients.
// With u=lam*w, max|w|=1, it bounds h=alpha(w)+(Phi-T4)/lam^4 from below on boxes. A model is a polynomial of degree three in the
// four scaled box variables with binary64 coefficients and a bound for the error, which includes all rounding errors.
#include <algorithm>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
constexpr int V = 4, N = 35;
static int ex[N][V], deg[N], np;
static struct { unsigned char a, b, c; } prod[200];
static void setup() {
    int k = 0;
    for (int d = 0; d <= 3; d++) for (int i = 0; i <= d; i++) for (int j = 0; i + j <= d; j++) for (int l = 0; i + j + l <= d; l++) { ex[k][0] = i; ex[k][1] = j; ex[k][2] = l; ex[k][3] = d - i - j - l; deg[k++] = d; }
    np = 0;
    for (int a = 0; a < N; a++) for (int b = 0; b < N; b++) if (deg[a] + deg[b] <= 3) for (int c = 0; c < N; c++) { bool ok = true; for (int i = 0; i < V; i++) ok &= ex[c][i] == ex[a][i] + ex[b][i]; if (ok) { prod[np].a = a; prod[np].b = b; prod[np++].c = c; } }
}
constexpr double UP = 1 + 1e-10, RND = 1e-14;
struct T { double c[N], r; };
static inline T con(double x) { T t; std::fill(t.c, t.c + N, 0.); t.c[0] = x; t.r = 0; return t; }
static inline double absum(const T& x) { double s = 0; for (double v : x.c) s += std::fabs(v); return s; }
static inline T operator+(const T& x, const T& y) { T z; double s = 0; for (int i = 0; i < N; i++) { z.c[i] = x.c[i] + y.c[i]; s += std::fabs(z.c[i]); } z.r = UP * (x.r + y.r + RND * s); return z; }
static inline T operator-(const T& x, const T& y) { T z; double s = 0; for (int i = 0; i < N; i++) { z.c[i] = x.c[i] - y.c[i]; s += std::fabs(z.c[i]); } z.r = UP * (x.r + y.r + RND * s); return z; }
static inline T operator*(double a, const T& x) { T z; double s = 0; for (int i = 0; i < N; i++) { z.c[i] = a * x.c[i]; s += std::fabs(z.c[i]); } z.r = UP * (std::fabs(a) * x.r + RND * s); return z; }
static T operator*(const T& x, const T& y) {
    T z; std::fill(z.c, z.c + N, 0.); for (int k = 0; k < np; k++) z.c[prod[k].c] += x.c[prod[k].a] * y.c[prod[k].b];
    double p[4] = {}, q[4] = {}; for (int i = 0; i < N; i++) { p[deg[i]] += std::fabs(x.c[i]); q[deg[i]] += std::fabs(y.c[i]); }
    double tail = p[3] * (q[1] + q[2] + q[3]) + p[2] * (q[2] + q[3]) + p[1] * q[3], P = p[0] + p[1] + p[2] + p[3], Q = q[0] + q[1] + q[2] + q[3];
    z.r = UP * (tail + x.r * (Q + y.r) + y.r * P + RND * P * Q); return z;
}
static bool broken;
static T inv(const T& x) {  // 1/(c+d) = (1-e+e^2-e^3)/c + error, e=d/c
    double c = x.c[0]; T e = (1 / c) * x; e.r = UP * (e.r + RND * absum(e)); e.c[0] = 0; double m = UP * (absum(e) + e.r); if (!(m < .9)) { broken = true; return con(0); }
    T s = con(1) - e * (con(1) - e * (con(1) - e)); s.r = UP * (s.r + m * m * m * m / (1 - m)); return (1 / c) * s;
}
static T root(const T& x) {  // sqrt(c+d) = sqrt(c)(1+e/2-e^2/8+e^3/16) + error
    double c = x.c[0]; if (!(c > 0)) { broken = true; return con(0); } T e = (1 / c) * x; e.r = UP * (e.r + RND * absum(e)); e.c[0] = 0; double m = UP * (absum(e) + e.r); if (!(m < .9)) { broken = true; return con(0); }
    T s = con(1) + e * (con(.5) + e * (con(-.125) + .0625 * e)); s.r = UP * (s.r + .0391 * m * m * m * m / (1 - m)); return std::sqrt(c) * s;
}
static inline T sq(const T& x) { return x * x; }
// lower and upper bounds over the box
static double lower(const T& x) { double s = x.c[0]; for (int i = 1; i < N; i++) { bool even = true; for (int k = 0; k < V; k++) even &= ex[i][k] % 2 == 0; s -= even ? std::max(0., -x.c[i]) : std::fabs(x.c[i]); } return s - x.r * UP - RND * absum(x); }
static double upper(const T& x) { double s = x.c[0]; for (int i = 1; i < N; i++) { bool even = true; for (int k = 0; k < V; k++) even &= ex[i][k] % 2 == 0; s += even ? std::max(0., x.c[i]) : std::fabs(x.c[i]); } return s + x.r * UP + RND * absum(x); }
struct Pair { double b, db, al[12], rho2, sep2; };  // |b - true b| <= db
struct Out { T h, g1, g2; };                       // h and the two domain functions rho^2-|u|^2, m-R0^2 G
static Out eval(const Pair& P, const T& lam, const T* w, double lamlo) {
    T bb = con(P.b); bb.r = P.db; T a = bb * (w[2] - w[0]), z = bb * (w[3] - w[1]), C = w[0] * w[2] - w[1] * w[3], F = w[0] * w[3] + w[1] * w[2], p = sq(w[0]) + sq(w[1]), q = sq(w[2]) + sq(w[3]), y = .5 * (p + q), aa = sq(a), zz = sq(z), az = a * z, CC = sq(C), FF = sq(F);
    T m1 = 2 * a, m2 = aa + zz + 2 * C, m3 = 2 * (a * C + z * F), m4 = CC + FF, g2 = 2 * y, g4 = p * q, L2 = sq(lam);
    T M = con(1) + lam * (m1 + lam * (m2 + lam * (m3 + lam * m4))), G = con(1) + L2 * (g2 + L2 * g4);
    Out o; o.g1 = con(P.rho2) - L2 * (2 * y); o.g2 = M - P.sep2 * G; const double* c = P.al;
    T al = aa * (c[0] * aa + c[1] * zz + c[3] * C + c[6] * y) + zz * (c[2] * zz + c[4] * C + c[7] * y) + c[5] * (az * F) + c[8] * CC + c[9] * FF + y * (c[10] * y + c[11] * C);
    T s1 = con(0) - m1, s2 = g2 - m2 - m1 * s1, s3 = con(0) - m3 - m2 * s1 - m1 * s2, s4 = g4 - m4 - m3 * s1 - m2 * s2 - m1 * s3;
    T e1 = .5 * s1, e2 = .5 * (s2 - sq(e1)), e3 = .5 * s3 - e1 * e2, e4 = .5 * (s4 - sq(e2)) - e1 * e3;
    T Me = lam * (m1 + lam * (2 * m2 + lam * (3 * m3 + 4 * (lam * m4)))), Ge = L2 * (2 * g2 + 4 * (L2 * g4)), Mi = inv(M), Gi = inv(G); if (broken) return o;
    T E = root(G * Mi); if (broken) return o; T le = Ge * Gi - Me * Mi;  // Euler derivative of E is E*le/2
    if (lamlo >= .07) {
        T Phi = E * (con(1) - .1 * le), T4 = con(1) + lam * (.8 * e1 + lam * (.6 * e2 + lam * (.4 * e3 + .2 * (lam * e4)))); Phi.r = UP * (Phi.r + RND * absum(Phi)); T4.r = UP * (T4.r + RND * absum(T4)); T li = inv(L2); if (broken) return o; o.h = al + (Phi - T4) * sq(li); return o;
    }
    T s5 = con(0) - m4 * s1 - m3 * s2 - m2 * s3 - m1 * s4, e5 = .5 * s5 - e1 * e4 - e2 * e3;
    T pp[11] = {con(1), 2 * e1, 2 * e2 + sq(e1), 2 * (e3 + e1 * e2), 2 * (e4 + e1 * e3) + sq(e2), 2 * (e5 + e1 * e4 + e2 * e3), 2 * (e1 * e5 + e2 * e4) + sq(e3), 2 * (e2 * e5 + e3 * e4), 2 * (e3 * e5) + sq(e4), 2 * (e4 * e5), sq(e5)};
    const T* mm[5] = {nullptr, &m1, &m2, &m3, &m4}; T R = con(0), Rp = con(0);
    for (int j = 14; j >= 6; j--) { T x = j <= 10 ? pp[j] : con(0); for (int i = 1; i <= 4; i++) if (j - i <= 10) x = x + *mm[i] * pp[j - i]; R = R * lam - x; Rp = Rp * lam - double(j) * x; }
    T Q = con(1) + lam * (e1 + lam * (e2 + lam * (e3 + lam * (e4 + lam * e5)))), Qe = lam * (e1 + lam * (2 * e2 + lam * (3 * e3 + lam * (4 * e4 + 5 * (lam * e5))))), Si = inv(E + Q); if (broken) return o;
    T Di = Mi * Si, Ee = .5 * (E * le); o.h = al + L2 * ((R - .2 * Rp) * Di + .2 * ((R * Di) * (Me * Mi + (Ee + Qe) * Si))); return o;
}
static long boxes;
static int deepest, face, side;
struct Box { double lo[4], hi[4]; int depth; };
static bool prove(const Pair& P, Box B, long limit) {
    std::vector<Box> st{B};
    while (!st.empty()) {
        B = st.back(); st.pop_back(); if (++boxes > limit || B.depth > 150) return false; deepest = std::max(deepest, B.depth);
        T v[5]; int k = 0; for (int i = -1; i < 4; i++) { if (i == face) { v[i] = con(side); continue; } double mid = .5 * (B.lo[k] + B.hi[k]), rad = UP * std::max(B.hi[k] - mid, mid - B.lo[k]); T x = con(mid); int s = 1; while (ex[s][k] != 1) s++; x.c[s] = rad; v[i < 0 ? 4 : i] = x; k++; }
        broken = false; Out o = eval(P, v[4], v, B.lo[0]);
        if (upper(o.g1) < 0 || upper(o.g2) < 0) continue;
        double w[4] = {};
        if (!broken) {
            if (lower(o.h) > 0) continue;
            // multipliers for the domain functions chosen to reduce the linear part
            int id[4]; for (int i = 0; i < 4; i++) { int s = 1; while (ex[s][i] != 1) s++; id[i] = s; }
            auto dot = [&](const T& x, const T& y) { double s = 0; for (int i : id) s += x.c[i] * y.c[i]; return s; };
            bool n1 = lower(o.g1) < 0 || o.g1.c[0] < 3 * std::sqrt(dot(o.g1, o.g1)), n2 = lower(o.g2) < 0 || o.g2.c[0] < 3 * std::sqrt(dot(o.g2, o.g2)); double a11 = dot(o.g1, o.g1), a22 = dot(o.g2, o.g2), a12 = dot(o.g1, o.g2), b1 = dot(o.h, o.g1), b2 = dot(o.h, o.g2); bool done = false;
            if (n1 && b1 > 0) done = lower(o.h - b1 / a11 * o.g1) > 0;
            if (!done && n2 && b2 > 0) done = lower(o.h - b2 / a22 * o.g2) > 0;
            if (!done && n1 && n2) { double D = a11 * a22 - a12 * a12, k1 = (b1 * a22 - b2 * a12) / D, k2 = (b2 * a11 - b1 * a12) / D; if (D > 1e-9 * a11 * a22 && k1 > 0 && k2 > 0) done = lower(o.h - k1 * o.g1 - k2 * o.g2) > 0; }
            if (done) continue;
            if (upper(o.h) < 0 && lower(o.g1) > 0 && lower(o.g2) > 0) return false;
            for (int i = 1; i < N; i++) for (int j = 0; j < 4; j++) w[j] += std::fabs(o.h.c[i]) * ex[i][j];
        }
        int s = 0; double best = -1; for (int j = 0; j < 4; j++) { double g = (broken ? 0 : w[j]) + (broken || o.h.r > .3 * w[j] ? (B.hi[j] - B.lo[j]) * (j ? .5 : 2.5) * (broken ? 1 : o.h.r) : 0); if (g > best) { best = g; s = j; } }
        double mid = .5 * (B.lo[s] + B.hi[s]); Box x = B, z = B; x.hi[s] = z.lo[s] = mid; x.depth = z.depth = B.depth + 1; st.push_back(x); st.push_back(z);
    }
    return true;
}
// stdin lines: name, bounds of b, upper bound of rho^2, lower bound of R0^2, twelve coefficients
int main(int argc, char** argv) {
    if (FLT_EVAL_METHOD != 0 || std::fegetround() != FE_TONEAREST) return 2; setup(); long limit = argc > 1 ? atol(argv[1]) : 100000000; char name[64]; double bl, bh; Pair P; int bad = 0;
    while (scanf("%63s %lf %lf %lf %lf", name, &bl, &bh, &P.rho2, &P.sep2) == 5) {
        for (double& c : P.al) if (scanf("%lf", &c) != 1) return 3; P.b = .5 * (bl + bh); P.db = 2 * (bh - bl) + 1e-15 * bh; boxes = 0; deepest = 0; bool ok = true; double lm = std::sqrt(P.rho2) * UP;
        // the maps (u_i,u_j) -> (-u_j,-u_i) and complex conjugation leave both sides unchanged, so three of the eight faces suffice
        for (int f = 0; f < 3 && ok; f++) { face = f == 2 ? 1 : 0; side = f == 1 ? -1 : 1; Box B{{0, -1, -1, -1}, {lm, 1, 1, 1}, 0}; ok = prove(P, B, limit); }
        printf("%s %s %ld %d\n", name, ok ? "VERIFIED" : "FAILED", boxes, deepest); fflush(stdout); bad += !ok;
    }
    return bad ? 1 : 0;
}
