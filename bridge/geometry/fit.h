#pragma once
// Portable optimizer from closing/search/fine.h at 03501cc, adapted for bridge/geometry.
// Discovery only. Optimiser for the spline bound of consistency/README.md with weights on the reference balls of lens/UNION.md.
//
// A face function is a sum of functions of one side and of side functions times signed angles. These are tabulated once per
// step on a side grid of width .0025 and interpolated, so sample points need not lie on the grid. A score is the bound minus U,
// computed from maxima that are refined off the grid. Scores are estimates only.
#define WIDE  // thirteen harmonics
#include "../../cells/graph.h"
#include <cstring>
#include <fstream>
#include <memory>

constexpr int R = 24;                                // columns of a harmonic factor
constexpr int K = 12, MC = 5 + K, NC = MC + K;       // spline knots, first shift coefficient, coefficients of an edge
constexpr int NB = 14;                               // listed references of a map
// Unknowns: factors, vertex multipliers, a common shift of the latter, edge coefficients, ball weights
constexpr int DY = N * R * L, DL = DY + N, DM = DL + 1, DB = DM + NC * E;
constexpr int DX = DB + NB, NZ = 8, DU = DX + E * NZ, NT = 512, D = DU + NT;
using Vec = array<double, D>;

struct Params {
    double t[L][N][R], lam[N], m[E][NC], beta[NB];
};
struct Interval {
    double a, b;
};
struct Reference {
    double free, h[E + NE];  // 22 - tau and the entries of the projector, edges before nonedges
};

// P_1, ..., P_L at 1 - d^2/2, then -1/d
inline void basis(double d, double* p) {
    double x = 1 - .5 * d * d, t = x, s = 1;
    for (int l = 1; l <= L; l++) {
        p[l - 1] = t;
        double h = ((2 * l + 1) * x * t - l * s) / (l + 1);
        s = t;
        t = h;
    }
    p[L] = -1 / d;
}

struct Fine {
    static constexpr int NF = 239, NS = 240;  // side values H0 + DH * k with k < NF
    static constexpr double H0 = .58, DH = .0025;
    static constexpr int CAP = 192;                           // sample points of a face
    static constexpr int NG = 512;                            // scoring grid of a nonedge
    static constexpr int NU = 20, NV = 14, NW = NU + 2 * NV;  // fitting points of a nonedge: uniform ones and two windows
    static constexpr int MH = 12;                             // memory of the quasi-Newton method
    static constexpr int CELLS = 343;

    struct Run {
        int c0, len, at, cell;  // consecutive third sides in one cell, starting at knot number at
    };
    struct Top {
        double v, y[3];
    };
    struct Samples {
        int n = 0, k[3][CAP];             // side numbers
        double w[3][CAP], s[3][CAP];      // interpolation weights and signed angles
    };
    struct Step {
        array<float, D> s, y;
        double rho, alpha;
    };
    struct Spread {
        double mean, sd;
        int e;
    };

    Graph G;
    Reference ref[NB];
    double r[NS], P[L][NS], inv[NS], tz[NS], b1[NS], b2[NS], hw[NS][2];  // basis functions on the sides
    int hk[NS];                                                          // first of the two active hat functions
    int nc = 0;
    vector<int> cs, first, ka, kb, kc;  // coarse sides, runs of each pair of sides, sides of the coarse knots
    vector<Run> runs;
    vector<double> A[3];
    double PN[NE][L + 1][NG], TN[NE][L + 1][NW];
    bool blocked[E] = {};
    int type[NE], peak[NE][2];
    int lo[E], hi[E], clo[E], chi[E];  // admitted sides lo..hi and coarse sides clo..chi-1
    Samples sel[F];
    double scale[D], coef[E + NE][L];
    double V[E][NS], W[E][NS], M[E][NS];  // half pair function, signed transfer and price of the angle
    Vec x, previous;
    Params par;
    double prox = 0;
    int parity = 0, drop = 0;
    vector<Step> hist = vector<Step>(MH);

    #include "geometry.h"

    // Signed angles of a triangle with circumradius at most lim
    static bool angles(const double* y, double* s, double lim = .607) {
        double a = y[0] * y[0], b = y[1] * y[1], c = y[2] * y[2];
        double d = 4 * b * c - (b + c - a) * (b + c - a);
        if (d <= 0 || a * b * c > lim * lim * d) return false;
        s[0] = asin((b + c - a) / (y[1] * y[2] * sqrt(4 - a)));
        s[1] = asin((a + c - b) / (y[0] * y[2] * sqrt(4 - b)));
        s[2] = asin((a + b - c) / (y[0] * y[1] * sqrt(4 - c)));
        return true;
    }

    bool build(const string& word, const string& references) {
        ifstream in(references);
        for (auto& q : ref) {
            in >> q.free;
            for (double& h : q.h) in >> h;
        }
        if (!in || !G.parse(word)) return false;
        for (int i = 0; i < NF; i++) {
            double d = H0 + DH * i, p[L + 1], z = (d - .60) * 20;
            basis(d, p);
            r[i] = d;
            for (int l = 0; l < L; l++) P[l][i] = p[l];
            inv[i] = p[L];
            tz[i] = d - .75;
            b1[i] = 5 * max(0., d - .83);
            b2[i] = 5 * max(0., d - 1.);
            int k = int(floor(z + 1e-9));
            hk[i] = min(k, K);
            hw[i][0] = k > K ? 0 : 1 - (z - k);
            hw[i][1] = k >= K ? 0 : z - k;
        }
        knots();
        const double mins[4] = {.925, 1.2, 1.5, 1.75};
        for (int t = 0; t < 4; t++)
            for (int j = 0; j < NG; j++) {
                double p[L + 1];
                basis(mins[t] + (2 - mins[t]) * j / (NG - 1.), p);
                for (int l = 0; l <= L; l++) PN[t][l][j] = p[l];
            }
        for (int e = 0; e < NE; e++) {
            type[e] = min(5, G.other[e].d) - 2;
            peak[e][0] = peak[e][1] = NG / 2;
        }
        const double lead[] = {.819316, .691215, .562342, .435317, .315180, .203317, .106896};
        for (int u = 0; u < DY; u++) {
            int l = u / (N * R);
            scale[u] = u % R || l >= 7 ? .55 : .035 / lead[l];
        }
        for (int i = 0; i < N; i++) scale[DY + i] = .04;
        scale[DL] = .12;
        for (int u = DM; u < DB; u++) {
            int z = (u - DM) % NC;
            scale[u] = z < 3 || (z >= 3 + K && z < MC) ? .08 : z < 3 + K ? .016 : .008;
        }
        for (int u = DB; u < D; u++) scale[u] = .03;
        return true;
    }

    // Triples of every fourth side, grouped by cells of width about .1 in each side
    void knots() {
        for (int i = 0; i < NF; i += 4) cs.push_back(i);
        if (cs.back() != NF - 1) cs.push_back(NF - 1);
        nc = cs.size();
        first.assign(nc * nc + 1, 0);
        auto part = [](double z) { return clamp(int(10 * z - 5.3), 0, 6); };
        for (int a = 0; a < nc; a++)
            for (int b = 0; b < nc; b++) {
                int begin = runs.size();
                for (int c = 0; c < nc; c++) {
                    double y[3] = {r[cs[a]], r[cs[b]], r[cs[c]]}, s[3];
                    if (!angles(y, s, .6072)) continue;
                    int cell = part(y[0]) * 49 + part(y[1]) * 7 + part(y[2]);
                    bool same = int(runs.size()) > begin && runs.back().cell == cell && runs.back().c0 + runs.back().len == c;
                    if (same)
                        runs.back().len++;
                    else
                        runs.push_back({c, 1, int(ka.size()), cell});
                    ka.push_back(a);
                    kb.push_back(b);
                    kc.push_back(c);
                    for (int j = 0; j < 3; j++) A[j].push_back(s[j]);
                }
                first[a * nc + b + 1] = runs.size();
            }
    }

    void region(const Interval* b) {
        for (int e = 0; e < E; e++) {
            lo[e] = b[e].a < .5839 ? 0 : int(lround((b[e].a - H0) / DH));
            hi[e] = int(lround((b[e].b - H0) / DH));
            clo[e] = 0;
            chi[e] = nc;
            while (cs[clo[e]] < lo[e]) clo[e]++;
            while (cs[chi[e] - 1] > hi[e]) chi[e]--;
        }
    }

    void virtual_box(istream& in) {
        int n, e;
        in >> n;
        while (n--) { in >> e; blocked[e] = true; }
        for (int i = 0; i < NE; i++) {
            double v;
            in >> v;
            assert(in);
            v *= .001;
            type[i] = i;
            for (int j = 0; j < NG; j++) {
                double g[L + 1];
                basis(v + (2 - v) * j / (NG - 1.), g);
                for (int k = 0; k <= L; k++) PN[i][k][j] = g[k];
            }
        }
    }

    void load(const Params& p) {
        fill(x.begin() + DX, x.end(), 0.);
        for (int u = 0; u < DY; u++) x[u] = p.t[u / (N * R)][u / R % N][u % R] / scale[u];
        for (int i = 0; i < N; i++) x[DY + i] = p.lam[i] / scale[DY + i];
        x[DL] = 0;
        for (int u = 0; u < NC * E; u++) x[DM + u] = p.m[u / NC][u % NC] / scale[DM + u];
        for (int b = 0; b < NB; b++) x[DB + b] = p.beta[b] / scale[DB + b];
    }

    void unpack(const Vec& v) {
        for (int i = DX; i < D; i++) prices[i] = max(0., v[i] * scale[i]);
        for (int u = 0; u < DY; u++) par.t[u / (N * R)][u / R % N][u % R] = scale[u] * v[u];
        for (int i = 0; i < N; i++) par.lam[i] = scale[DY + i] * v[DY + i] + scale[DL] * v[DL];
        for (int e = 0; e < E; e++)
            for (int j = 0; j < NC; j++) {
                double m = scale[DM + NC * e + j] * v[DM + NC * e + j];
                par.m[e][j] = j < 3 + K ? (blocked[e] ? 0. : max(0., m)) : m;
            }
        for (int b = 0; b < NB; b++) par.beta[b] = max(0., scale[DB + b] * v[DB + b]);
        for (int e = 0; e < E + NE; e++) {
            auto p = e < E ? G.edge[e] : G.other[e - E];
            for (int l = 0; l < L; l++) {
                const double *a = par.t[l][p.i], *b = par.t[l][p.j];
                double y = 0;
                for (int q = 0; q < R; q++) y += a[q] * b[q];
                coef[e][l] = y;
            }
            for (int b = 0; b < NB; b++) coef[e][0] -= 2 * par.beta[b] * ref[b].h[e];
        }
    }

    void sides() {
        for (int e = 0; e < E; e++) {
            int a = lo[e], b = hi[e] + 1;
            double *v = V[e], *w = W[e], *m = M[e];
            const double* c = par.m[e];
            for (int i = a; i < b; i++) v[i] = inv[i];
            for (int l = 0; l < L; l++) {
                double z = coef[e][l];
                const double* p = P[l];
                for (int i = a; i < b; i++) v[i] += z * p[i];
            }
            double h[K + 3] = {}, s[K + 3] = {};
            for (int k = 0; k < K; k++) {
                h[k + 1] = c[3 + k];
                s[k + 1] = c[MC + k];
            }
            for (int i = a; i < b; i++) {
                int k = hk[i] + 1;
                v[i] *= .5;
                w[i] = tz[i] * (c[3 + K] + tz[i] * c[4 + K]) + hw[i][0] * s[k] + hw[i][1] * s[k + 1];
                m[i] = c[0] + b1[i] * c[1] + b2[i] * c[2] + hw[i][0] * h[k] + hw[i][1] * h[k + 1];
            }
            for (const auto& cut : items[e])
                for (int i = a; i < b; i++) v[i] += .5 * prices[cut.index] * cut.values[i];
        }
    }

    // Functions of side j of face f and the coefficient of its signed angle
    void faceside(int f, int j, double* q, double* m) const {
        const Face& a = G.face[f];
        int e = a.e[j];
        double g = a.sign[j], l = par.lam[a.i[(j + 1) % 3]] + par.lam[a.i[(j + 2) % 3]];
        for (int i = lo[e]; i <= hi[e]; i++) {
            q[i] = V[e][i] + g * W[e][i];
            m[i] = M[e][i] + l;
        }
    }

    double constant() const {
        double v = 0;
        for (int i = 0; i < N; i++) v -= 2 * M_PI * par.lam[i];
        for (int b = 0; b < NB; b++) v += par.beta[b] * ref[b].free;
        return v;
    }

    double at(const double (*q)[NS], const double (*m)[NS], const double* y) const {
        double s[3], t = 0;
        if (!angles(y, s)) return -1e300;
        for (int j = 0; j < 3; j++) {
            double z = (y[j] - H0) / DH;
            int k = min(int(z), NF - 2);
            double w = z - k;
            double a = q[j][k] + (w > 1e-9 ? w * (q[j][k + 1] - q[j][k]) : 0);
            double b = m[j][k] + (w > 1e-9 ? w * (m[j][k + 1] - m[j][k]) : 0);
            t += a + s[j] * b;
        }
        return t + contribution(current_face, y);
    }

    // Last admissible point on the way from an admissible point a towards b
    static double reach(const double* a, const double* b, int steps, double* y) {
        double c = 0, d = 1, s[3];
        for (int k = 0; k < steps; k++) {
            double u = .5 * (c + d);
            for (int j = 0; j < 3; j++) y[j] = a[j] + u * (b[j] - a[j]);
            (angles(y, s) ? c : d) = u;
        }
        for (int j = 0; j < 3; j++) y[j] = a[j] + c * (b[j] - a[j]);
        return c;
    }

    // Pattern search in the box, stopping at the circumradius bound where necessary
    void refine(const double (*q)[NS], const double (*m)[NS], const double* bl, const double* bh, Top& t) const {
        for (double h : {.005, .0025, .00125, .0006})
            for (int it = 0; it < 4; it++) {
                Top best = t;
                for (int d = 0; d < 27; d++) {
                    if (d == 13) continue;
                    int o[3] = {d % 3 - 1, d / 3 % 3 - 1, d / 9 - 1};
                    double y[3];
                    bool same = true;
                    for (int j = 0; j < 3; j++) {
                        y[j] = min(bh[j], max(bl[j], t.y[j] + h * o[j]));
                        same &= y[j] == t.y[j];
                    }
                    if (same) continue;
                    double v = at(q, m, y);
                    if (v < -1e200) {
                        double z[3];
                        if (reach(t.y, y, 9, z) == 0) continue;
                        copy(z, z + 3, y);
                        v = at(q, m, y);
                    }
                    if (v > best.v) {
                        best.v = v;
                        copy(y, y + 3, best.y);
                    }
                }
                if (best.v <= t.v + 1e-9) break;
                t = best;
            }
    }

    void push(Samples& S, const Top& t) {
        for (int i = 0; i < S.n; i++) {
            double d = 0;
            for (int j = 0; j < 3; j++) d = max(d, fabs(H0 + DH * (S.k[j][i] + S.w[j][i]) - t.y[j]));
            if (d < 4e-4) return;
        }
        double s[3];
        if (!angles(t.y, s, .61)) return;
        int i = S.n < CAP ? S.n++ : drop++ % CAP;
        contribution(current_face, t.y, i);
        for (int j = 0; j < 3; j++) {
            double z = (t.y[j] - H0) / DH;
            int k = min(int(z), NF - 2);
            S.k[j][i] = k;
            S.w[j][i] = z - k;
            S.s[j][i] = s[j];
        }
    }

    // Best coarse knot of every cell. A quick pass visits every second value of two sides, alternating between calls.
    void scan(int f, const double (*q)[NS], const double (*m)[NS], bool quick, double* top, int* which) const {
        const Face& a = G.face[f];
        double cq[3][64], cm[3][64], buf[64];
        int l[3], h[3];
        for (int j = 0; j < 3; j++) {
            l[j] = clo[a.e[j]];
            h[j] = chi[a.e[j]];
            for (int i = l[j]; i < h[j]; i++) {
                cq[j][i] = q[j][cs[i]];
                cm[j][i] = m[j][cs[i]];
            }
        }
        int stride = quick ? 2 : 1;
        int s0 = quick && h[0] - l[0] > 3 ? parity : 0, s1 = quick && h[1] - l[1] > 3 ? parity : 0;
        fill_n(top, CELLS, -1e9);
        for (int i = l[0] + s0; i < h[0]; i += stride)
            for (int k = l[1] + s1; k < h[1]; k += stride) {
                double base = cq[0][i] + cq[1][k], m0 = cm[0][i], m1 = cm[1][k];
                for (int z = first[i * nc + k]; z < first[i * nc + k + 1]; z++) {
                    const Run& u = runs[z];
                    int from = max(u.c0, l[2]), to = min(u.c0 + u.len, h[2]), w = to - from, g = u.at + from - u.c0;
                    if (w <= 0) continue;
                    const double *a0 = &A[0][g], *a1 = &A[1][g], *a2 = &A[2][g], *q2 = &cq[2][from], *m2 = &cm[2][from];
                    double mx = -1e300;
                    for (int c = 0; c < w; c++) {
                        double y = base + a0[c] * m0 + a1[c] * m1 + a2[c] * m2[c] + q2[c];
                        if (diagonals) {
                            double s[3] = {r[cs[i]], r[cs[k]], r[cs[from + c]]};
                            y += contribution(f, s);
                        }
                        buf[c] = y;
                        mx = max(mx, y);
                    }
                    if (mx > top[u.cell]) {
                        int c = 0;
                        while (buf[c] < mx) c++;
                        top[u.cell] = mx;
                        which[u.cell] = g + c;
                    }
                }
            }
    }

    // Refined local maxima of face f. Returns none if its box contains no admitted triangle.
    vector<Top> maxima(int f, int add, bool quick) const {
        current_face = f;
        const Face& a = G.face[f];
        double q[3][NS], m[3][NS], bl[3], bh[3], top[CELLS];
        int which[CELLS], order[CELLS], n = 0;
        for (int j = 0; j < 3; j++) {
            faceside(f, j, q[j], m[j]);
            bl[j] = r[lo[a.e[j]]];
            bh[j] = r[hi[a.e[j]]];
        }
        scan(f, q, m, quick, top, which);
        for (int c = 0; c < CELLS; c++)
            if (top[c] > -1e8) order[n++] = c;
        vector<Top> out;
        if (!n) {  // a small box may avoid all coarse knots
            Top t{-1e300, {}};
            for (int k = 0; k < 343; k++) {
                double y[3] = {bl[0] + (bh[0] - bl[0]) * (k % 7) / 6, bl[1] + (bh[1] - bl[1]) * (k / 7 % 7) / 6,
                               bl[2] + (bh[2] - bl[2]) * (k / 49) / 6};
                double v = at(q, m, y);
                if (v > t.v) {
                    t.v = v;
                    copy(y, y + 3, t.y);
                }
            }
            if (t.v < -1e200) return out;
            refine(q, m, bl, bh, t);
            out.push_back(t);
            return out;
        }
        int count = min({quick ? max(add, 12) : max(add, 28), n, 64});
        partial_sort(order, order + count, order + n, [&](int c, int d) { return top[c] > top[d]; });
        for (int z = 0; z < count; z++) {
            if (z >= 8 && top[order[z]] < top[order[0]] - .02) break;
            int g = which[order[z]];
            Top t{0, {r[cs[ka[g]]], r[cs[kb[g]]], r[cs[kc[g]]]}};
            t.v = at(q, m, t.y);
            if (t.v < -1e200) {  // a coarse knot just outside the circumradius bound
                double inside[3], s[3], y[3];
                for (int j = 0; j < 3; j++) inside[j] = min(bh[j], max(bl[j], .85));
                if (!angles(inside, s)) continue;
                reach(inside, t.y, 14, y);
                copy(y, y + 3, t.y);
                t.v = at(q, m, t.y);
            }
            refine(q, m, bl, bh, t);
            out.push_back(t);
        }
        return out;
    }

    // Score of the region at x. With add > 0 the maxima become samples for the next fit. A quick score is only an estimate.
    double rescore(int add, bool quick = false) {
        unpack(x);
        sides();
        parity ^= 1;
        double value = constant();
        for (int u = 0; u < DY; u++) {
            double t = x[u] * scale[u];
            value += .5 * t * t;
        }
        for (int f = 0; f < F; f++) {
            auto T = maxima(f, add, quick);
            double best = -1e300;
            for (auto& t : T) best = max(best, t.v);
            if (best < -1e200) return 100;  // the region has no realisation
            value += best;
            if (add > 0)
                for (auto& t : T) push(sel[f], t);
        }
        for (int e = 0; e < NE; e++) {
            const auto& T = PN[type[e]];
            double u[NG];
            for (int j = 0; j < NG; j++) u[j] = T[L][j];
            for (int l = 0; l < L; l++) {
                double c = coef[E + e][l];
                for (int j = 0; j < NG; j++) u[j] += c * T[l][j];
            }
            for (const auto& cut : items[E + e])
                for (int j = 0; j < NG; j++) u[j] += prices[cut.index] * cut.values[j];
            int b = max_element(u, u + NG) - u;
            double v = u[b];
            if (b > 0 && b < NG - 1) {
                double p = u[b - 1] - 2 * u[b] + u[b + 1], g = .5 * (u[b + 1] - u[b - 1]);
                if (p < 0) v -= .5 * g * g / p;
            }
            value += v;
            if (add > 0) window(e, b);
        }
        return -value - U;
    }

    // Fitting points of a nonedge: uniform ones and windows about its two latest maxima
    void window(int e, int b) {
        if (abs(b - peak[e][0]) > 2) {
            peak[e][1] = peak[e][0];
            peak[e][0] = b;
        }
        const auto& T = PN[type[e]];
        int n = 0;
        auto column = [&](int j) {
            for (int l = 0; l <= L; l++) TN[e][l][n] = T[l][j];
            for (auto& cut : items[E + e]) cut.selected[n] = cut.values[j];
            n++;
        };
        for (int k = 0; k < NU; k++) column(k * (NG - 1) / (NU - 1));
        for (int w = 0; w < 2; w++) {
            int c = clamp(peak[e][w], 2 * NV, NG - 1 - 2 * NV);
            for (int k = 0; k < NV; k++) column(clamp(c + (2 * k - NV + 1) * (w ? 2 : 1), 0, NG - 1));
        }
    }

    // Drop samples outside the region
    void prune() {
        for (int f = 0; f < F; f++) {
            Samples& S = sel[f];
            const Face& a = G.face[f];
            int n = 0;
            for (int i = 0; i < S.n; i++) {
                bool ok = true;
                for (int j = 0; j < 3; j++) {
                    double z = S.k[j][i] + S.w[j][i];
                    ok &= z >= lo[a.e[j]] - 1e-6 && z <= hi[a.e[j]] + 1e-6;
                }
                if (!ok) continue;
                for (int j = 0; j < 3; j++) {
                    S.k[j][n] = S.k[j][i];
                    S.w[j][n] = S.w[j][i];
                    S.s[j][n] = S.s[j][i];
                    if (diagonals)
                        for (int l = 0; l < NZ; l++) terms[f][j][l][n] = terms[f][j][l][i];
                }
                n++;
            }
            S.n = n;
        }
    }

    // Smoothed maximum. The entries are replaced by weights with sum one. The exponential is approximate.
    static double softmax(double* u, int n, double sig) {
        double m = u[0], s = 0, c = 1 / sig / 64;
        for (int i = 1; i < n; i++) m = max(m, u[i]);
        for (int i = 0; i < n; i++) {
            double y = 1 + (u[i] - m) * c;
            y = y > 0 ? y : 0;
            for (int k = 0; k < 6; k++) y *= y;
            u[i] = y;
            s += y;
        }
        double z = 1 / s;
        for (int i = 0; i < n; i++) u[i] *= z;
        return m + sig * log(s);
    }

    void values(int f, double* u) const {
        const Samples& S = sel[f];
        double q[NS], m[NS];
        fill_n(u, S.n, 0.);
        for (int j = 0; j < 3; j++) {
            if (diagonals)
                for (int l = 0; l < NZ; l++)
                    for (int i = 0; i < S.n; i++) u[i] += prices[DX + NZ * G.face[f].e[j] + l] * terms[f][j][l][i];
            faceside(f, j, q, m);
            const int* k = S.k[j];
            const double *w = S.w[j], *s = S.s[j];
            for (int i = 0; i < S.n; i++) {
                int a = k[i];
                double z = w[i], y = 1 - z, qa = q[a] * y, ma = m[a] * y;
                if (z > 0) {
                    qa += q[a + 1] * z;
                    ma += m[a + 1] * z;
                }
                u[i] += qa + s[i] * ma;
            }
        }
    }

    // Smoothed objective on the samples and its gradient
    double eval(const Vec& v, Vec& g, double sig) {
        static thread_local double g0[E][NS], gs[E][NS], g1[E][NS], gr[E + NE][L], dm[E][NC];
        unpack(v);
        sides();
        memset(g0, 0, sizeof g0);
        memset(gs, 0, sizeof gs);
        memset(g1, 0, sizeof g1);
        memset(dm, 0, sizeof dm);
        fill_n(price_gradient, D, 0.);
        double val = constant(), dl[N];
        fill_n(dl, N, -2 * M_PI);
        for (int f = 0; f < F; f++) {
            const Face& a = G.face[f];
            const Samples& S = sel[f];
            double u[CAP];
            values(f, u);
            val += softmax(u, S.n, sig);
            for (int j = 0; j < 3; j++) {
                int e = a.e[j];
                if (diagonals)
                    for (int l = 0; l < NZ; l++)
                        for (int i = 0; i < S.n; i++) price_gradient[DX + NZ * e + l] += u[i] * terms[f][j][l][i];
                double sg = a.sign[j], *p0 = g0[e], *ps = gs[e], *p1 = g1[e], tot = 0;
                for (int i = 0; i < S.n; i++) {
                    double w = u[i];
                    if (w == 0) continue;
                    int k = S.k[j][i];
                    double z = w * S.s[j][i], t = S.w[j][i], y = 1 - t;
                    p0[k] += w * y;
                    p0[k + 1] += w * t;
                    ps[k] += sg * w * y;
                    ps[k + 1] += sg * w * t;
                    p1[k] += z * y;
                    p1[k + 1] += z * t;
                    tot += z;
                }
                dl[a.i[(j + 1) % 3]] += tot;
                dl[a.i[(j + 2) % 3]] += tot;
            }
        }
        for (int e = 0; e < E; e++) {
            for (int l = 0; l < L; l++) {
                double z = 0;
                const double *p = P[l], *w = g0[e];
                for (int i = lo[e]; i <= hi[e]; i++) z += w[i] * p[i];
                gr[e][l] = .5 * z;
            }
            for (const auto& cut : items[e])
                for (int i = lo[e]; i <= hi[e]; i++) price_gradient[cut.index] += .5 * g0[e][i] * cut.values[i];
            double *d = dm[e], h[K + 3] = {}, s[K + 3] = {};
            for (int i = lo[e]; i <= hi[e]; i++) {
                double w = gs[e][i], y = g1[e][i];
                if (w == 0 && y == 0) continue;
                int k = hk[i] + 1;
                d[0] += y;
                d[1] += y * b1[i];
                d[2] += y * b2[i];
                d[3 + K] += w * tz[i];
                d[4 + K] += w * tz[i] * tz[i];
                h[k] += y * hw[i][0];
                h[k + 1] += y * hw[i][1];
                s[k] += w * hw[i][0];
                s[k + 1] += w * hw[i][1];
            }
            for (int k = 0; k < K; k++) {
                d[3 + k] = h[k + 1];
                d[MC + k] = s[k + 1];
            }
        }
        for (int e = 0; e < NE; e++) {
            const auto& T = TN[e];
            double u[NW];
            for (int j = 0; j < NW; j++) u[j] = T[L][j];
            for (int l = 0; l < L; l++) {
                double c = coef[E + e][l];
                for (int j = 0; j < NW; j++) u[j] += c * T[l][j];
            }
            adjust(e, u);
            val += softmax(u, NW, sig);
            for (const auto& cut : items[E + e])
                for (int j = 0; j < NW; j++) price_gradient[cut.index] += u[j] * cut.selected[j];
            for (int l = 0; l < L; l++) {
                double z = 0;
                for (int j = 0; j < NW; j++) z += u[j] * T[l][j];
                gr[E + e][l] = z;
            }
        }
        for (int u = 0; u < DY; u++) {
            double t = v[u] * scale[u];
            g[u] = t;
            val += .5 * t * t;
        }
        for (int e = 0; e < E + NE; e++) {
            auto p = e < E ? G.edge[e] : G.other[e - E];
            for (int l = 0; l < L; l++) {
                double c = gr[e][l], *ga = &g[(l * N + p.i) * R], *gb = &g[(l * N + p.j) * R];
                const double *ti = par.t[l][p.i], *tj = par.t[l][p.j];
                for (int q = 0; q < R; q++) {
                    ga[q] += c * tj[q];
                    gb[q] += c * ti[q];
                }
            }
        }
        for (int u = 0; u < DY; u++) g[u] *= scale[u];
        double s = 0;
        for (int i = 0; i < N; i++) {
            s += dl[i];
            g[DY + i] = scale[DY + i] * dl[i];
        }
        g[DL] = scale[DL] * s;
        for (int e = 0; e < E; e++)
            for (int z = 0; z < NC; z++) {
                int u = DM + NC * e + z;
                g[u] = z < 3 + K && (blocked[e] || (v[u] <= 0 && dm[e][z] > 0)) ? 0 : scale[u] * dm[e][z];
            }
        for (int b = 0; b < NB; b++) {
            double z = ref[b].free;
            for (int e = 0; e < E + NE; e++) z -= 2 * ref[b].h[e] * gr[e][0];
            g[DB + b] = v[DB + b] <= 0 && z > 0 ? 0 : scale[DB + b] * z;
        }
        for (int i = DX; i < D; i++)
            g[i] = v[i] <= 0 && price_gradient[i] > 0 ? 0 : scale[i] * price_gradient[i];
        if (prox > 0)
            for (int u = 0; u < D; u++) {
                double t = v[u] - previous[u];
                val += prox * t * t;
                g[u] += 2 * prox * t;
            }
        return val;
    }

    static double dot(const array<float, D>& a, const Vec& b) {
        double t = 0;
        for (int i = 0; i < D; i++) t += double(a[i]) * b[i];
        return t;
    }

    // Limited-memory quasi-Newton steps. Prices of angles and ball weights stay nonnegative.
    void fit(double sig, int steps) {
        Vec g, d, trial, gt;
        int head = 0, used = 0;
        double unit = .002;
        previous = x;
        double v = eval(x, g, sig);
        for (int it = 0; it < steps; it++) {
            d = g;
            for (int j = 0; j < used; j++) {
                Step& h = hist[(head + MH - 1 - j) % MH];
                h.alpha = h.rho * dot(h.s, d);
                float a = -h.alpha;
                for (int k = 0; k < D; k++) d[k] += a * h.y[k];
            }
            for (int k = 0; k < D; k++) d[k] *= unit;
            for (int j = used - 1; j >= 0; j--) {
                Step& h = hist[(head + MH - 1 - j) % MH];
                float b = h.alpha - h.rho * dot(h.y, d);
                for (int k = 0; k < D; k++) d[k] += b * h.s[k];
            }
            double step = 1, w = 0;
            for (int search = 0; search < 10; search++) {
                for (int k = 0; k < D; k++) trial[k] = x[k] - step * d[k];
                for (int k = DM; k < DB; k += NC)
                    for (int z = 0; z < 3 + K; z++) trial[k + z] = max(0., trial[k + z]);
                for (int k = DB; k < D; k++) trial[k] = max(0., trial[k]);
                w = eval(trial, gt, sig);
                if (w <= v + 1e-11 || search == 9) break;
                step *= .4;
            }
            Step& h = hist[head];
            double den = 0, yy = 0;
            for (int k = 0; k < D; k++) {
                double a = trial[k] - x[k], b = gt[k] - g[k];
                h.s[k] = a;
                h.y[k] = b;
                den += a * b;
                yy += b * b;
            }
            if (den > 1e-13) {
                unit = den / yy;
                h.rho = 1 / den;
                head = (head + 1) % MH;
                used = min(used + 1, MH);
            } else {
                used = 0;
                unit = .0002;
            }
            x = trial;
            v = w;
            g = gt;
        }
    }

    // Mean and spread of every edge in the relaxed optimum given by the samples, widest first
    vector<Spread> spread(double sig) {
        double w0[E] = {}, w1[E] = {}, w2[E] = {};
        unpack(x);
        sides();
        for (int f = 0; f < F; f++) {
            const Samples& S = sel[f];
            double u[CAP];
            values(f, u);
            softmax(u, S.n, sig);
            for (int j = 0; j < 3; j++)
                for (int i = 0; i < S.n; i++) {
                    int e = G.face[f].e[j];
                    double z = H0 + DH * (S.k[j][i] + S.w[j][i]);
                    w0[e] += u[i];
                    w1[e] += u[i] * z;
                    w2[e] += u[i] * z * z;
                }
        }
        vector<Spread> out;
        for (int e = 0; e < E; e++) {
            double m = w1[e] / w0[e];
            out.push_back({m, sqrt(max(0., w2[e] / w0[e] - m * m)), e});
        }
        sort(out.begin(), out.end(), [](auto& a, auto& b) { return a.sd > b.sd; });
        return out;
    }
};
