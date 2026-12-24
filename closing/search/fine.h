#pragma once
// Discovery only. Optimiser for the spline bound of consistency/README.md with weights on the reference balls of lens/UNION.md.
//
// The objective is a sum of maxima, one over triangles for every face and one over distances for every nonedge. A fit works with
// smoothed maxima over sample points: the local maxima found by rescore() on each face, and fixed points and two windows on each
// nonedge. Factors of the harmonic matrices keep only as many columns as fitted solutions need.
//
// The code needs AVX-512 and the vector functions of glibc (-lmvec). A slower portable version is in commit 03501cc.
#if !defined(__AVX512F__) || !defined(__AVX512DQ__) || !defined(__AVX512VL__)
#error "AVX-512 is required"
#endif
#define WIDE  // thirteen harmonics
#include "../../cells/graph.h"
#include <cstring>
#include <fstream>
#include <immintrin.h>
#include <memory>
#include <random>

constexpr int R = 24;                           // columns of a stored harmonic factor
constexpr int K = 12, NP = 3 + K, NC = NP + 2 + K;  // knots; prices of an angle and all coefficients of an edge
constexpr int NB = 14;                          // listed references of a map
constexpr int RANK[L] = {20, 11, 8, 9, 9, 6, 3, 3, 3, 2, 2, 2, 2};  // columns in use
constexpr int first_column(int l) { return l ? first_column(l - 1) + RANK[l - 1] : 0; }
constexpr int RS = first_column(L - 1) + RANK[L - 1];
// Unknowns: factors by columns, vertex multipliers, a common shift of the latter, edge coefficients, ball weights
constexpr int DY = N * RS, DL = DY + N, DM = DL + 1, DB = DM + NC * E, D = DB + NB, DP = (D + 15) / 16 * 16;

using F8 = __m512d;
using F16 = __m512;
using I16 = __m512i;
inline F16 all(float x) { return _mm512_set1_ps(x); }
inline F8 wide(const float* p) { return _mm512_cvtps_pd(_mm256_loadu_ps(p)); }

struct Params {
    double t[L][N][R], lam[N], m[E][NC], beta[NB];
};
struct Interval {
    double a, b;
};
struct Reference {
    double free, h[E + NE];  // 22 - tau and the entries of the projector, edges before nonedges
};
struct alignas(64) Vec {
    double v[DP] = {};
    double& operator[](int i) { return v[i]; }
    double operator[](int i) const { return v[i]; }
};
struct alignas(64) Low {
    float v[DP] = {};
};

// exp(x) for x <= 0
inline F16 exponential(F16 x) {
    x = _mm512_max_ps(x, all(-87));
    F16 k = _mm512_roundscale_ps(x * all(1.44269504f), 0), r = _mm512_fnmadd_ps(k, all(.693145752f), x), p = all(1 / 720.f);
    r = _mm512_fnmadd_ps(k, all(1.42860677e-6f), r);
    for (float c : {1 / 120.f, 1 / 24.f, 1 / 6.f, .5f, 1.f, 1.f}) p = _mm512_fmadd_ps(p, r, all(c));
    return _mm512_scalef_ps(p, k);
}
inline F16 arcsine(F16 x) {
    F16 a = _mm512_min_ps(_mm512_abs_ps(x), all(1)), p = all(4.2163199048e-2f);
    __mmask16 big = _mm512_cmp_ps_mask(a, all(.5f), _CMP_GT_OQ);
    F16 z = _mm512_mask_mul_ps(a * a, big, all(.5f), all(1) - a), s = _mm512_mask_sqrt_ps(a, big, z);
    for (float c : {2.4181311049e-2f, 4.5470025998e-2f, 7.4953002686e-2f, 1.6666752422e-1f}) p = _mm512_fmadd_ps(p, z, all(c));
    p = _mm512_fmadd_ps(p * z, s, s);
    p = _mm512_mask_sub_ps(p, big, all(1.57079632679f), p + p);
    return _mm512_or_ps(p, _mm512_and_ps(x, all(-0.f)));
}

// P_1, ..., P_L at 1 - d^2/2, then -1/d
inline void harmonics(double d, double* p) {
    double x = 1 - .5 * d * d, t = x, s = 1;
    for (int l = 1; l <= L; l++) {
        p[l - 1] = t;
        double h = ((2 * l + 1) * x * t - l * s) / (l + 1);
        s = t;
        t = h;
    }
    p[L] = -1 / d;
}
// Functions of an edge: 15 for the price of its angles, 14 for the transfer between its faces
inline void splines(double d, double* p) {
    double z = d - .75, g = (d - .60) * 20;
    p[0] = 1;
    p[1] = 5 * max(0., z - .08);
    p[2] = 5 * max(0., z - .25);
    p[NP] = z;
    p[NP + 1] = z * z;
    for (int k = 0; k < K; k++) p[3 + k] = p[NP + 2 + k] = max(0., 1 - fabs(g - k));
}

struct Fine {
    static constexpr int NS = 240, NG = 256, CAP = 64, MH = 12;  // sides, distances, samples of a face, memory of the fit
    static constexpr double H0 = .58, DH = .0025;  // sides H0 + DH * i
    static constexpr double LIM = .607;            // largest circumradius
    static constexpr int W = 48;                   // functions of an edge with padding: 13 harmonics, and 29 splines from place 16

    struct Top {
        double v, y[3];
    };
    // A sample triangle with the functions of its sides, half of the energy and the sums of two signed angles
    struct alignas(64) Sample {
        float f[3][W];
        double base, corner[3], y[3];
    };
    struct Secant {
        Low s, y;
        double rho, alpha;
    };
    struct Spread {
        double mean, sd;
        int e;
    };
    // Signed angles on a grid of triangles with spacing .02: opposite to the first side and to the last one
    struct alignas(64) Geometry {
        float s[32][32][32], t[32][32][32];
        uint32_t near[32][32], inside[32][32];
    };
    // Functions of the sides of one face on the fine grid
    struct alignas(64) Lines {
        float q[3 * NS], m[3 * NS], lo[3], hi[3];
    };
    // Functions of a nonedge on its grid of distances and on 32 uniform points
    struct alignas(64) Distances {
        float all[L + 1][NG], few[L + 1][32];
    };

    Graph G;
    Reference ref[NB];
    alignas(64) float basis[L + 1 + NC][NS];
    unique_ptr<Geometry[]> geo = make_unique<Geometry[]>(2);
    Distances dist[4];
    int grid[2][32], at[E + NE], ta[E + NE], type[NE], window[NE][2];
    int lo[E], hi[E];  // admitted sides
    vector<Sample> sel[F];
    alignas(64) float V[E][NS], T[E][NS], M[E][NS];  // half pair function, transfer and price
    Vec x, previous, scale;
    Params par;
    alignas(64) double Y[RS][32], C[E][W], cn[NE][16], c0[NE][16], top0[NE];
    alignas(64) float base[NE][64];
    double lam[N], beta[NB], prox = 0;
    int round = 0;
    vector<Secant> hist = vector<Secant>(MH);
    mt19937 noise{1};

    static double side(int i) { return H0 + DH * i; }
    // Signed angles of a triangle with circumradius at most lim
    static bool angles(const double* y, double* s, double lim) {
        double a = y[0] * y[0], b = y[1] * y[1], c = y[2] * y[2], d = 4 * b * c - (b + c - a) * (b + c - a);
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
        double p[L + 1 + NC];
        for (int i = 0; i < NS; i++) {
            harmonics(side(i), p);
            splines(side(i), p + L + 1);
            for (int c = 0; c < L + 1 + NC; c++) basis[c][i] = c <= L ? .5 * p[c] : p[c];
        }
        for (int g = 0; g < 2; g++) {
            for (int k = 0; k < 32; k++) grid[g][k] = k < 30 ? 8 * k + 4 * g : k == 30 && !g ? 238 : -1;
            for (int i = 0; i < 32 * 32 * 32; i++) {
                int a = i / 1024, b = i / 32 % 32, c = i % 32;
                double y[3], s[3] = {};
                bool ok = grid[g][a] >= 0 && grid[g][b] >= 0 && grid[g][c] >= 0;
                y[0] = side(grid[g][a]), y[1] = side(grid[g][b]), y[2] = side(grid[g][c]);
                bool inside = ok && angles(y, s, LIM), near = inside || (ok && angles(y, s, 1.04 * LIM));
                geo[g].s[a][b][c] = s[0];
                geo[g].t[a][b][c] = s[2];
                if (!c) geo[g].near[a][b] = geo[g].inside[a][b] = 0;
                geo[g].near[a][b] |= uint32_t(near) << c;
                geo[g].inside[a][b] |= uint32_t(inside) << c;
            }
        }
        const double least[4] = {.925, 1.2, 1.5, 1.75};
        for (int t = 0; t < 4; t++)
            for (int j = 0; j < NG + 32; j++) {
                harmonics(least[t] + (2 - least[t]) * (j < NG ? j / (NG - 1.) : (j - NG) / 31.), p);
                for (int l = 0; l <= L; l++) (j < NG ? dist[t].all[l][j] : dist[t].few[l][j - NG]) = p[l];
            }
        for (int e = 0; e < E + NE; e++) {
            const Pair& q = e < E ? G.edge[e] : G.other[e - E];
            at[e] = 32 * q.i + q.j;
            ta[e] = 32 * q.j + q.i;
            if (e >= E) type[e - E] = min(5, q.d) - 2, window[e - E][0] = window[e - E][1] = NG / 2;
        }
        const double lead[] = {.819316, .691215, .562342, .435317, .315180, .203317, .106896};
        for (int l = 0; l < L; l++)
            for (int q = 0; q < RANK[l]; q++)
                for (int i = 0; i < N; i++) scale[(first_column(l) + q) * N + i] = q || l >= 7 ? .55 : .035 / lead[l];
        for (int i = 0; i < N; i++) scale[DY + i] = .04;
        scale[DL] = .12;
        for (int u = 0; u < NC * E; u++) {
            int c = u % NC;
            scale[DM + u] = c < 3 || c == NP || c == NP + 1 ? .08 : c < NP ? .016 : .008;
        }
        for (int b = 0; b < NB; b++) scale[DB + b] = .03;
        return true;
    }

    void region(const Interval* b) {
        for (int e = 0; e < E; e++) {
            lo[e] = b[e].a < .5839 ? 0 : int(lround((b[e].a - H0) / DH));
            hi[e] = int(lround((b[e].b - H0) / DH));
        }
    }

    // Rotate the columns of the factors so that those in use carry most. The first one of the first seven keeps its role.
    void load(const Params& p) {
        for (int l = 0; l < L; l++) {
            const int keep = l < 7, n = R - keep, m = RANK[l] - keep;
            double A[N][R], B[R][R] = {}, Q[R][R] = {}, rest = 0;
            for (int i = 0; i < N; i++) {
                if (keep) x[first_column(l) * N + i] = p.t[l][i][0];
                for (int q = 0; q < n; q++) A[i][q] = p.t[l][i][q + keep];
                for (int q = m; q < n; q++) rest += A[i][q] * A[i][q];
            }
            int order[R];
            for (int q = 0; q < n; q++) Q[q][q] = 1, order[q] = q;
            if (rest > 0) {
                for (int a = 0; a < n; a++)
                    for (int b = 0; b < n; b++)
                        for (int i = 0; i < N; i++) B[a][b] += A[i][a] * A[i][b];
                for (int sweep = 0; sweep < 12; sweep++)  // Jacobi rotations
                    for (int a = 0; a < n; a++)
                        for (int b = a + 1; b < n; b++) {
                            if (fabs(B[a][b]) < 1e-15) continue;
                            double z = (B[b][b] - B[a][a]) / (2 * B[a][b]), t = (z > 0 ? 1 : -1) / (fabs(z) + sqrt(1 + z * z));
                            double c = 1 / sqrt(1 + t * t), s = t * c;
                            auto turn = [&](double& u, double& v) {
                                double w = c * u - s * v;
                                v = s * u + c * v;
                                u = w;
                            };
                            for (int k = 0; k < n; k++) turn(B[a][k], B[b][k]);
                            for (int k = 0; k < n; k++) turn(B[k][a], B[k][b]), turn(Q[k][a], Q[k][b]);
                        }
                sort(order, order + n, [&](int a, int b) { return B[a][a] > B[b][b]; });
            }
            for (int q = 0; q < m; q++) {
                double norm = 0, *y = &x[(first_column(l) + keep + q) * N];
                for (int i = 0; i < N; i++) {
                    y[i] = 0;
                    for (int k = 0; k < n; k++) y[i] += A[i][k] * Q[k][order[q]];
                    norm += y[i] * y[i];
                }
                if (norm < 1e-7)  // a vanishing column could never grow
                    for (int i = 0; i < N; i++) y[i] += 2e-4 * normal_distribution<double>()(noise);
            }
        }
        for (int i = 0; i < N; i++) x[DY + i] = p.lam[i];
        x[DL] = 0;
        copy(p.m[0], p.m[0] + NC * E, x.v + DM);
        copy(p.beta, p.beta + NB, x.v + DB);
        for (int u = 0; u < D; u++) x[u] /= scale[u];
    }

    // Parameters and coefficients of all pair functions
    void unpack(const Vec& v) {
        for (int c = 0; c < RS; c++)
            for (int i = 0; i < N; i++) Y[c][i] = scale[c * N + i] * v[c * N + i];
        for (int i = 0; i < N; i++) lam[i] = scale[DY + i] * v[DY + i] + scale[DL] * v[DL];
        for (int e = 0; e < E; e++) {
            double* c = C[e] + 16;
            for (int j = 0; j < NC; j++) c[j] = scale[DM + NC * e + j] * v[DM + NC * e + j];
            for (int j = 0; j < NP; j++) c[j] = max(0., c[j]);
        }
        for (int b = 0; b < NB; b++) beta[b] = max(0., scale[DB + b] * v[DB + b]);
        alignas(64) double Z[N * 32];
        for (int l = 0; l < L; l++) {
            for (int i = 0; i < N; i++)
                for (int h = i / 8; h < 4; h++) {  // entries above the diagonal
                    F8 t = _mm512_setzero_pd();
                    for (int c = first_column(l); c < first_column(l) + RANK[l]; c++) t += _mm512_set1_pd(Y[c][i]) * _mm512_load_pd(Y[c] + 8 * h);
                    _mm512_store_pd(Z + 32 * i + 8 * h, t);
                }
            for (int e = 0; e < E; e++) C[e][l] = Z[at[e]];
            for (int e = 0; e < NE; e++) cn[e][l] = Z[at[E + e]];
        }
        for (int b = 0; b < NB; b++)
            if (beta[b] > 0) {
                for (int e = 0; e < E; e++) C[e][0] -= 2 * beta[b] * ref[b].h[e];
                for (int e = 0; e < NE; e++) cn[e][0] -= 2 * beta[b] * ref[b].h[E + e];
            }
    }
    double constant() const {
        double v = 0;
        for (int i = 0; i < N; i++) v -= 2 * M_PI * lam[i];
        for (int b = 0; b < NB; b++) v += beta[b] * ref[b].free;
        for (int c = 0; c < RS; c++)
            for (int i = 0; i < N; i++) v += .5 * Y[c][i] * Y[c][i];
        return v;
    }
    void store() {
        memset(&par, 0, sizeof par);
        for (int l = 0; l < L; l++)
            for (int q = 0; q < RANK[l]; q++)
                for (int i = 0; i < N; i++) par.t[l][i][q] = Y[first_column(l) + q][i];
        copy(lam, lam + N, par.lam);
        for (int e = 0; e < E; e++) copy(C[e] + 16, C[e] + 16 + NC, par.m[e]);
        copy(beta, beta + NB, par.beta);
    }

    // Functions of all edges on the fine grid
    void sides() {
        for (int e = 0; e < E; e++) {
            alignas(64) float c[W];
            for (int j = 0; j < W; j++) c[j] = C[e][j];
            for (int i = 0; i < NS; i += 16) {
                F16 v = _mm512_load_ps(basis[L] + i), t = _mm512_setzero_ps(), m = t;
                for (int l = 0; l < L; l++) v += all(c[l]) * _mm512_load_ps(basis[l] + i);
                for (int j = 0; j < NP; j++) m += all(c[16 + j]) * _mm512_load_ps(basis[L + 1 + j] + i);
                for (int j = NP; j < NC; j++) t += all(c[16 + j]) * _mm512_load_ps(basis[L + 1 + j] + i);
                _mm512_store_ps(V[e] + i, v);
                _mm512_store_ps(T[e] + i, t);
                _mm512_store_ps(M[e] + i, m);
            }
        }
    }
    void lines(int f, Lines& A) const {
        const Face& a = G.face[f];
        for (int j = 0; j < 3; j++) {
            const int e = a.e[j];
            const float s = a.sign[j], l = lam[a.i[(j + 1) % 3]] + lam[a.i[(j + 2) % 3]];
            for (int i = 0; i < NS; i++) A.q[j * NS + i] = V[e][i] + s * T[e][i];
            for (int i = 0; i < NS; i++) A.m[j * NS + i] = M[e][i] + l;
            A.lo[j] = side(lo[e]);
            A.hi[j] = side(hi[e]);
        }
    }

    // Face function from the values q of its sides and the coefficients m of the signed angles.
    // The square of LIM over the circumradius is returned in room.
    static F16 triangle(const F16* y, const F16* q, const F16* m, F16& room) {
        F16 a = y[0] * y[0], b = y[1] * y[1], c = y[2] * y[2], u = b + c - a, v = a + c - b, w = a + b - c;
        room = all(LIM * LIM) * (all(4) * b * c - u * u) / (a * b * c);
        auto angle = [](F16 u, F16 z) {
            F16 r = _mm512_rsqrt14_ps(z);
            return arcsine(u * r * (all(1.5f) - all(.5f) * z * r * r));
        };
        return q[0] + q[1] + q[2] + m[0] * angle(u, b * c * (all(4) - a)) + m[1] * angle(v, a * c * (all(4) - b)) + m[2] * angle(w, a * b * (all(4) - c));
    }
    static void interpolate(const Lines& A, F16 y, I16 place, F16& q, F16& m) {
        F16 g = (y - all(H0)) * all(1 / DH);
        I16 i = _mm512_max_epi32(_mm512_min_epi32(_mm512_cvttps_epi32(g), _mm512_set1_epi32(NS - 2)), _mm512_setzero_si512());
        g = g - _mm512_cvtepi32_ps(i);
        i = _mm512_add_epi32(i, place);
        F16 a = _mm512_i32gather_ps(i, A.q, 4), b = _mm512_i32gather_ps(i, A.m, 4);
        q = a + g * (_mm512_i32gather_ps(i, A.q + 1, 4) - a);
        m = b + g * (_mm512_i32gather_ps(i, A.m + 1, 4) - b);
    }
    // Pattern search on 27 points at a time. Triangles with too large circumradius are scaled down.
    static void refine(const Lines& A, Top& t, float least) {
        struct Stencil {
            I16 p[3][2], place;
            Stencil() {
                alignas(64) int q[3][2][16], w[16];
                for (int i = 0; i < 32; i++) {
                    int k = i < 27 ? i : 13;
                    q[0][i / 16][i % 16] = k % 3;
                    q[1][i / 16][i % 16] = 3 + k / 3 % 3;
                    q[2][i / 16][i % 16] = 6 + k / 9;
                }
                for (int i = 0; i < 16; i++) w[i] = NS * min(2, i / 3);
                for (int j = 0; j < 6; j++) p[j / 2][j % 2] = _mm512_load_si512(q[j / 2][j % 2]);
                place = _mm512_load_si512(w);
            }
        };
        static const Stencil I;
        float v = -1e9f, y[3] = {float(t.y[0]), float(t.y[1]), float(t.y[2])}, h = .01f;
        for (int it = 0; it < 40 && h > least; it++) {
            alignas(64) float z[16], u[32], w[3][32];
            for (int i = 0; i < 16; i++) z[i] = i < 9 ? min(A.hi[i / 3], max(A.lo[i / 3], y[i / 3] + h * (i % 3 - 1))) : 1;
            F16 a = _mm512_load_ps(z), b, c;
            interpolate(A, a, I.place, b, c);
            for (int k = 0; k < 2; k++) {
                F16 s[3], q[3], m[3], room;
                for (int j = 0; j < 3; j++) {
                    s[j] = _mm512_permutexvar_ps(I.p[j][k], a);
                    q[j] = _mm512_permutexvar_ps(I.p[j][k], b);
                    m[j] = _mm512_permutexvar_ps(I.p[j][k], c);
                }
                F16 r = triangle(s, q, m, room);
                if (__mmask16 out = _mm512_cmp_ps_mask(room, all(1), _CMP_LT_OQ)) {
                    __mmask16 ok = _mm512_cmp_ps_mask(room, all(.5f), _CMP_GT_OQ);
                    F16 factor = _mm512_mask_mul_ps(all(1), out, _mm512_sqrt_ps(_mm512_max_ps(room, all(.1f))), all(1 - 3e-7f));
                    for (int j = 0; j < 3; j++) {
                        s[j] = s[j] * factor;
                        ok &= _mm512_cmp_ps_mask(s[j], all(A.lo[j] - 1e-6f), _CMP_GE_OQ);
                        interpolate(A, s[j], _mm512_set1_epi32(NS * j), q[j], m[j]);
                    }
                    r = _mm512_mask_blend_ps(ok, all(-1e9f), triangle(s, q, m, room));
                }
                _mm512_store_ps(u + 16 * k, r);
                for (int j = 0; j < 3; j++) _mm512_store_ps(w[j] + 16 * k, s[j]);
            }
            int k = max_element(u, u + 27) - u;
            if (u[k] > v + 1e-6f) {
                v = u[k];
                for (int j = 0; j < 3; j++) y[j] = w[j][k];
            } else {
                h *= .5f;
            }
        }
        t.v = v;
        for (int j = 0; j < 3; j++) t.y[j] = y[j];
    }
    // Value in double precision
    double exact(int f, const double* y) const {
        const Face& a = G.face[f];
        double s[3], p[L + 1], q[NC], u = 0;
        if (!angles(y, s, LIM * (1 + 1e-6))) return -1e300;
        for (int j = 0; j < 3; j++) {
            const double* c = C[a.e[j]];
            harmonics(y[j], p);
            splines(y[j], q);
            double v = p[L], t = 0, m = lam[a.i[(j + 1) % 3]] + lam[a.i[(j + 2) % 3]];
            for (int l = 0; l < L; l++) v += c[l] * p[l];
            for (int k = 0; k < NP; k++) m += c[16 + k] * q[k];
            for (int k = NP; k < NC; k++) t += c[16 + k] * q[k];
            u += .5 * v + a.sign[j] * t + s[j] * m;
        }
        return u;
    }

    // Local maxima of face f within slack of the largest one, from one grid or both. None if there is no admitted triangle.
    void maxima(int f, float slack, int grids, float least, vector<Top>& out) {
        static thread_local struct alignas(64) {
            float v[34][34][32];
        } cube;
        const F16 none = all(-1e6f);
        Lines A;
        lines(f, A);
        out.clear();
        float best = -1e5f;
        for (int g = 0; g < 2; g++) {
            if (!(grids >> g & 1)) continue;
            const Geometry& Q = geo[g];
            alignas(64) float q[3][32], m[3][32];
            int from[3], to[3];
            uint32_t last = 0;
            for (int j = 0; j < 3; j++) {
                from[j] = 32, to[j] = 0;
                for (int k = 0; k < 32; k++) {
                    const int i = grid[g][k], e = G.face[f].e[j];
                    const bool ok = i >= lo[e] && i <= hi[e] && i >= 0;
                    q[j][k] = ok ? A.q[j * NS + i] : 0;
                    m[j][k] = ok ? A.m[j * NS + i] : 0;
                    if (ok) from[j] = min(from[j], k), to[j] = k + 1;
                    if (ok && j == 2) last |= 1u << k;
                }
            }
            if (from[0] >= to[0] || from[1] >= to[1] || !last) continue;
            for (int i = from[0]; i <= to[0] + 1; i++)
                for (int j : {from[1], to[1] + 1}) _mm512_store_ps(cube.v[i][j], none), _mm512_store_ps(cube.v[i][j] + 16, none);
            for (int j = from[1]; j <= to[1] + 1; j++)
                for (int i : {from[0], to[0] + 1}) _mm512_store_ps(cube.v[i][j], none), _mm512_store_ps(cube.v[i][j] + 16, none);
            F16 top = none;
            for (int i = from[0]; i < to[0]; i++)
                for (int j = from[1]; j < to[1]; j++) {
                    const uint32_t near = Q.near[i][j] & last, inside = Q.inside[i][j] & last;
                    const F16 c = all(q[0][i] + q[1][j]), a = all(m[0][i]), b = all(m[1][j]);
                    for (int h = 0; h < 32; h += 16) {
                        F16 v = c + _mm512_load_ps(q[2] + h) + a * _mm512_load_ps(Q.s[i][j] + h) + b * _mm512_load_ps(Q.s[j][i] + h) +
                                _mm512_load_ps(m[2] + h) * _mm512_load_ps(Q.t[i][j] + h);
                        _mm512_store_ps(cube.v[i + 1][j + 1] + h, _mm512_mask_blend_ps(near >> h, none, v));
                        top = _mm512_mask_max_ps(top, inside >> h, top, v);
                    }
                }
            best = max(best, _mm512_reduce_max_ps(top));
            const F16 bar = all(best - slack);
            for (int i = from[0] + 1; i <= to[0]; i++)
                for (int j = from[1] + 1; j <= to[1]; j++)
                    for (int h = 0; h < 32; h += 16) {
                        const F16 v = _mm512_load_ps(cube.v[i][j] + h);
                        unsigned todo = _mm512_cmp_ps_mask(v, bar, _CMP_GE_OQ);
                        for (int k = 0; k < 9 && todo; k++) {
                            const I16 a = _mm512_load_si512(cube.v[i + k / 3 - 1][j + k % 3 - 1]), b = _mm512_load_si512(cube.v[i + k / 3 - 1][j + k % 3 - 1] + 16);
                            const I16 z = _mm512_castps_si512(none);
                            F16 l = _mm512_castsi512_ps(h ? _mm512_alignr_epi32(b, a, 15) : _mm512_alignr_epi32(a, z, 15));
                            F16 r = _mm512_castsi512_ps(h ? _mm512_alignr_epi32(z, b, 1) : _mm512_alignr_epi32(b, a, 1));
                            F16 u = _mm512_max_ps(l, r);
                            if (k != 4) u = _mm512_max_ps(u, _mm512_castsi512_ps(h ? b : a));
                            todo &= _mm512_cmp_ps_mask(v, u, _CMP_GE_OQ);
                        }
                        for (; todo; todo &= todo - 1) {
                            int k = h + __builtin_ctz(todo);
                            out.push_back({cube.v[i][j][k], {side(grid[g][i - 1]), side(grid[g][j - 1]), side(grid[g][k])}});
                        }
                    }
        }
        if (out.empty())  // a small box may avoid the grid
            for (int k = 0; k < 125; k++) {
                Top t{best, {}};
                double s[3];
                const int o[3] = {k % 5, k / 5 % 5, k / 25};
                for (int j = 0; j < 3; j++) t.y[j] = A.lo[j] + (A.hi[j] - A.lo[j]) * o[j] / 4.;
                if (angles(t.y, s, LIM)) out.push_back(t);
            }
        size_t n = 0;
        for (auto& t : out)
            if (t.v >= best - slack) {
                refine(A, t, least);
                if (t.v > -1e5) out[n++] = t;
            }
        out.resize(n);
    }

    void push(int f, const double* y) {
        const Face& a = G.face[f];
        for (auto& s : sel[f])
            if (max({fabs(s.y[0] - y[0]), fabs(s.y[1] - y[1]), fabs(s.y[2] - y[2])}) < 4e-4) return;
        double s[3], p[L + 1], q[NC];
        if (!angles(y, s, 1.01 * LIM)) return;
        if (sel[f].size() >= CAP) sel[f].erase(sel[f].begin());
        Sample z{};
        for (int j = 0; j < 3; j++) {
            harmonics(y[j], p);
            splines(y[j], q);
            for (int l = 0; l < L; l++) z.f[j][l] = .5 * p[l];
            for (int c = 0; c < NC; c++) z.f[j][16 + c] = (c < NP ? s[j] : a.sign[j]) * q[c];
            z.base += .5 * p[L];
            z.corner[j] = s[(j + 1) % 3] + s[(j + 2) % 3];
            z.y[j] = y[j];
        }
        sel[f].push_back(z);
    }
    // Drop samples outside the region
    void prune() {
        for (int f = 0; f < F; f++)
            erase_if(sel[f], [&](const Sample& s) {
                for (int j = 0; j < 3; j++) {
                    int e = G.face[f].e[j];
                    if (s.y[j] < side(lo[e]) - 1e-6 || s.y[j] > side(hi[e]) + 1e-6) return true;
                }
                return false;
            });
    }

    // Score of the region at x. With add the maxima become samples for the next fit.
    double rescore(bool add, bool quick = false) {
        static thread_local vector<Top> tops;
        unpack(x);
        store();
        sides();
        double val = constant();
        const int grids = quick ? 1 << (round++ & 1) : 3;
        for (int f = 0; f < F; f++) {
            maxima(f, add ? .02f : .006f, grids, quick ? .001f : .0003f, tops);
            double best = -1e300;
            for (auto& t : tops) best = max(best, quick ? t.v : exact(f, t.y));
            if (best < -1e200) return 100;  // the region has no realisation
            val += best;
            if (add) for (auto& t : tops) push(f, t.y);
        }
        for (int e = 0; e < NE; e++) {
            const auto& A = dist[type[e]].all;
            alignas(64) float u[NG];
            for (int j = 0; j < NG; j += 16) {
                F16 v = _mm512_load_ps(A[L] + j);
                for (int l = 0; l < L; l++) v += all(cn[e][l]) * _mm512_load_ps(A[l] + j);
                _mm512_store_ps(u + j, v);
            }
            const int b = max_element(u, u + NG) - u;
            auto value = [&](int j) {
                double v = A[L][j];
                for (int l = 0; l < L; l++) v += cn[e][l] * A[l][j];
                return v;
            };
            double v = value(b);
            if (b > 0 && b < NG - 1) {  // parabola through three points
                double y = value(b - 1), z = value(b + 1), p = y - 2 * v + z, g = .5 * (z - y);
                if (p < 0) v -= .5 * g * g / p;
            }
            val += v;
            if (!add) continue;
            // One window about the maximum and one about the largest value elsewhere
            for (int j = max(0, b - 11); j < min(NG, b + 12); j++) u[j] = -1e9f;
            window[e][0] = clamp(b - 8, 0, NG - 16);
            window[e][1] = clamp(int(max_element(u, u + NG) - u) - 8, 0, NG - 16);
        }
        return -val - U;
    }

    // Functions of the nonedges are computed relative to their values here, which allows single precision.
    void centre() {
        unpack(x);
        memcpy(c0, cn, sizeof c0);
        for (int e = 0; e < NE; e++) {
            const Distances& A = dist[type[e]];
            alignas(64) double u[64];
            for (int h = 0; h < 64; h += 8) {
                auto row = [&](int l) { return wide(h < 32 ? A.few[l] + h : A.all[l] + window[e][h >= 48] + h % 16); };
                F8 v = row(L);
                for (int l = 0; l < L; l++) v += _mm512_set1_pd(cn[e][l]) * row(l);
                _mm512_store_pd(u + h, v);
            }
            top0[e] = *max_element(u, u + 64);
            for (int j = 0; j < 64; j++) base[e][j] = u[j] - top0[e];
        }
    }

    // Smoothed objective on the samples and its gradient
    double eval(const Vec& v, Vec& g, double sig) {
        alignas(64) static thread_local double GC[E][W];
        alignas(64) static thread_local float gn[NE][16];
        alignas(64) double sum[(F + NE + 7) / 8 * 8], dl[N];
        unpack(v);
        memset(GC, 0, sizeof GC);
        double val = constant();
        fill_n(dl, N, -2 * M_PI);
        fill(sum, end(sum), 1.);
        for (int f = 0; f < F; f++) {
            const Face& a = G.face[f];
            const int n = sel[f].size();
            alignas(64) double u[CAP];
            double top = -1e300;
            for (int i = 0; i < n; i++) {
                const Sample& s = sel[f][i];
                F8 t = _mm512_setzero_pd();
                for (int j = 0; j < 3; j++)
                    for (int c = 0; c < W; c += 8) t += _mm512_load_pd(C[a.e[j]] + c) * wide(s.f[j] + c);
                u[i] = _mm512_reduce_add_pd(t) + s.base + lam[a.i[0]] * s.corner[0] + lam[a.i[1]] * s.corner[1] + lam[a.i[2]] * s.corner[2];
                top = max(top, u[i]);
            }
            double z = 0;
#pragma omp simd reduction(+ : z)
            for (int i = 0; i < n; i++) z += u[i] = exp(max(-700., (u[i] - top) / sig));
            for (int i = 0; i < n; i++) {
                const double w = u[i] / z;
                if (w < 1e-12) continue;
                const Sample& s = sel[f][i];
                for (int j = 0; j < 3; j++) {
                    dl[a.i[j]] += w * s.corner[j];
                    double* q = GC[a.e[j]];
                    for (int c = 0; c < W; c += 8) _mm512_store_pd(q + c, _mm512_load_pd(q + c) + _mm512_set1_pd(w) * wide(s.f[j] + c));
                }
            }
            val += top;
            sum[f] = z;
        }
        const F16 sharp = all(1 / sig);
        for (int e = 0; e < NE; e++) {
            const Distances& A = dist[type[e]];
            const int a = window[e][0], b = window[e][1];
            F16 u[4], w[4];
            for (int h = 0; h < 4; h++) u[h] = _mm512_load_ps(base[e] + 16 * h);
            for (int l = 0; l < L; l++) {
                const F16 c = all(cn[e][l] - c0[e][l]);
                u[0] = _mm512_fmadd_ps(c, _mm512_load_ps(A.few[l]), u[0]);
                u[1] = _mm512_fmadd_ps(c, _mm512_load_ps(A.few[l] + 16), u[1]);
                u[2] = _mm512_fmadd_ps(c, _mm512_loadu_ps(A.all[l] + a), u[2]);
                u[3] = _mm512_fmadd_ps(c, _mm512_loadu_ps(A.all[l] + b), u[3]);
            }
            const float top = _mm512_reduce_max_ps(_mm512_max_ps(_mm512_max_ps(u[0], u[1]), _mm512_max_ps(u[2], u[3])));
            for (int h = 0; h < 4; h++) w[h] = exponential((u[h] - all(top)) * sharp);
            const float z = _mm512_reduce_add_ps(w[0] + w[1] + w[2] + w[3]);
            val += top0[e] + top;
            sum[F + e] = z;
            for (int h = 0; h < 4; h++) w[h] = w[h] * all(1 / z);
            for (int l = 0; l < L; l++)
                gn[e][l] = _mm512_reduce_add_ps(w[0] * _mm512_load_ps(A.few[l]) + w[1] * _mm512_load_ps(A.few[l] + 16) +
                                                w[2] * _mm512_loadu_ps(A.all[l] + a) + w[3] * _mm512_loadu_ps(A.all[l] + b));
        }
        double entropy = 0;
#pragma omp simd reduction(+ : entropy)
        for (int i = 0; i < int(size(sum)); i++) entropy += log(sum[i]);
        val += sig * entropy;

        alignas(64) float Z[N * 32] = {}, t[32];
        for (int l = 0; l < L; l++) {
            for (int e = 0; e < E; e++) Z[at[e]] = Z[ta[e]] = GC[e][l];
            for (int e = 0; e < NE; e++) Z[at[E + e]] = Z[ta[E + e]] = gn[e][l];
            for (int c = first_column(l); c < first_column(l) + RANK[l]; c++) {
                F16 a = _mm512_setzero_ps(), b = a;
                for (int i = 0; i < N; i++) {
                    const F16 k = all(Y[c][i]);
                    a = _mm512_fmadd_ps(k, _mm512_load_ps(Z + 32 * i), a);
                    b = _mm512_fmadd_ps(k, _mm512_load_ps(Z + 32 * i + 16), b);
                }
                _mm512_store_ps(t, a);
                _mm512_store_ps(t + 16, b);
                for (int i = 0; i < N; i++) g[c * N + i] = scale[c * N + i] * (Y[c][i] + t[i]);
            }
        }
        double s = 0;
        for (int i = 0; i < N; i++) s += dl[i], g[DY + i] = scale[DY + i] * dl[i];
        g[DL] = scale[DL] * s;
        for (int e = 0; e < E; e++) {
            const int o = DM + NC * e;
            for (int c = 0; c < NC; c++) g[o + c] = scale[o + c] * GC[e][16 + c];
            for (int c = 0; c < NP; c++) g[o + c] = v[o + c] <= 0 && g[o + c] > 0 ? 0 : g[o + c];
        }
        for (int b = 0; b < NB; b++) {
            double z = ref[b].free;
            for (int e = 0; e < E; e++) z -= 2 * ref[b].h[e] * GC[e][0];
            for (int e = 0; e < NE; e++) z -= 2 * ref[b].h[E + e] * gn[e][0];
            g[DB + b] = v[DB + b] <= 0 && z > 0 ? 0 : scale[DB + b] * z;
        }
        if (prox > 0)
            for (int u = 0; u < D; u++) {
                const double t = v[u] - previous[u];
                val += prox * t * t;
                g[u] += 2 * prox * t;
            }
        return val;
    }

    static double dot(const Low& a, const Low& b) {
        F16 s = _mm512_setzero_ps(), t = s;
        for (int i = 0; i < DP; i += 32) {
            s = _mm512_fmadd_ps(_mm512_load_ps(a.v + i), _mm512_load_ps(b.v + i), s);
            if (i + 16 < DP) t = _mm512_fmadd_ps(_mm512_load_ps(a.v + i + 16), _mm512_load_ps(b.v + i + 16), t);
        }
        return _mm512_reduce_add_ps(s + t);
    }
    static void add(Low& d, float c, const Low& s) {
        for (int i = 0; i < DP; i++) d.v[i] += c * s.v[i];
    }

    // Limited-memory quasi-Newton steps. Prices of angles and ball weights stay nonnegative.
    void fit(double sig, int steps) {
        static thread_local Vec g, trial, gt;
        static thread_local Low d;
        int head = 0, used = 0;
        double unit = .002;
        previous = x;
        centre();
        double v = eval(x, g, sig);
        for (int it = 0; it < steps; it++) {
            for (int k = 0; k < DP; k++) d.v[k] = g.v[k];
            for (int j = 0; j < used; j++) {
                Secant& h = hist[(head + MH - 1 - j) % MH];
                h.alpha = h.rho * dot(h.s, d);
                add(d, -h.alpha, h.y);
            }
            for (int k = 0; k < DP; k++) d.v[k] *= float(unit);
            for (int j = used - 1; j >= 0; j--) {
                Secant& h = hist[(head + MH - 1 - j) % MH];
                add(d, h.alpha - h.rho * dot(h.y, d), h.s);
            }
            double step = 1, w = 0;
            for (int search = 0; search < 10; search++) {
                for (int k = 0; k < DP; k++) trial.v[k] = x.v[k] - step * d.v[k];
                for (int k = DM; k < DB; k += NC)
                    for (int c = 0; c < NP; c++) trial[k + c] = max(0., trial[k + c]);
                for (int k = DB; k < D; k++) trial[k] = max(0., trial[k]);
                w = eval(trial, gt, sig);
                if (w <= v + 1e-9) break;
                step *= .4;
            }
            Secant& h = hist[head];
            double den = 0, yy = 0;
            for (int k = 0; k < DP; k++) {
                const double a = trial.v[k] - x.v[k], b = gt.v[k] - g.v[k];
                h.s.v[k] = a;
                h.y.v[k] = b;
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
            swap(x, trial);
            swap(g, gt);
            v = w;
        }
    }

    // Mean and spread of every edge in the relaxed optimum given by the samples, widest first
    vector<Spread> spread(double sig) {
        double w0[E] = {}, w1[E] = {}, w2[E] = {};
        unpack(x);
        for (int f = 0; f < F; f++) {
            vector<double> u;
            for (auto& s : sel[f]) u.push_back(exact(f, s.y));
            const double top = *max_element(u.begin(), u.end());
            double z = 0;
            for (double& a : u) z += a = exp(max(-700., (a - top) / sig));
            for (size_t i = 0; i < u.size(); i++)
                for (int j = 0; j < 3; j++) {
                    const int e = G.face[f].e[j];
                    const double y = sel[f][i].y[j], w = u[i] / z;
                    w0[e] += w;
                    w1[e] += w * y;
                    w2[e] += w * y * y;
                }
        }
        vector<Spread> out;
        for (int e = 0; e < E; e++) {
            const double m = w1[e] / w0[e];
            out.push_back({m, sqrt(max(0., w2[e] / w0[e] - m * m)), e});
        }
        sort(out.begin(), out.end(), [](auto& a, auto& b) { return a.sd > b.sd; });
        return out;
    }
};
