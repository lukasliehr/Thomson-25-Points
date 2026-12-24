// Ball arithmetic for the quartic certificates. Includes the earlier ball operations, pair expansions and dot-product bounds.
#include "../softplus/gram.cpp"

namespace wide {
constexpr int T = 1 + N + K;
static Ball scalar(double v) { Ball b(v); b.validate(); return b; }
static void write(Ball v, size_t k, double* c, double* r) { v.validate(); c[k] = v.x; r[k] = v.e; }

// Cubic and quartic forms of the comparison polynomial at the reference. edges: the rows used by Lifts::edge with zero remainder
// coefficients. alpha: twelve coefficients per pair of the subtracted quartic form in
// a^4, a^2b^2, b^4, a^2C, b^2C, abD, a^2y, b^2y, C^2, D^2, y^2, Cy with A=a+ib, B=C+iD.
extern "C" int expansion(const double* edges, const double* alpha, double* C, double* Cr, double* Q, double* Qr) {
    try {
        need(std::fegetround() == FE_TONEAREST);
        Lifts t;
        for (int p = 0; p < COUNT; ++p) t.edge(p, edges + 2 * p * width);
        auto c = product(t.c, t.d, N, K, 4 * COUNT);
        for (int i = 0; i < N * K; ++i) write(c[i], i, C, Cr);
        t.l.resize(8 * COUNT * K); t.r.resize(8 * COUNT * K);
        auto q = product(t.l, t.r, K, K, 8 * COUNT);
        vector<Ball> l(6 * COUNT * K), r(6 * COUNT * K);
        for (int p = 0; p < COUNT; ++p) {
            const double* ptr = edges + 2 * p * width;
            Linear Z[8];
            for (auto& row : Z) for (auto& x : row.a) x = read(ptr);
            for (int i = 0; i < 4; ++i) read(ptr);
            Ball en = -read(ptr);
            const auto &[xi, yi, xj, yj, a, b, n, m] = Z;
            Ball c[12];
            for (int i = 0; i < 12; ++i) c[i] = en * scalar(alpha[12 * p + i]);
            for (int h = 0; h < K; ++h) {
                int i = t.ii[h], j = t.jj[h];
                Ball A2 = a(i) * a(j), B2 = b(i) * b(j), AB = sym(a, b, i, j);
                Ball F = sym(xi, xj, i, j) - sym(yi, yj, i, j), G = sym(xi, yj, i, j) + sym(yi, xj, i, j);
                Ball Y = (xi(i) * xi(j) + yi(i) * yi(j) + xj(i) * xj(j) + yj(i) * yj(j)) * 0.5;
                auto put = [&](int k, Ball x, Ball y) { l[(6 * p + k) * K + h] = x; r[(6 * p + k) * K + h] = y; };
                put(0, A2, c[0] * A2 + c[3] * F + c[6] * Y);
                put(1, B2, c[2] * B2 + c[4] * F + c[7] * Y);
                put(2, AB, c[1] * AB + c[5] * G);
                put(3, F, c[8] * F + c[11] * Y);
                put(4, G, c[9] * G);
                put(5, Y, c[10] * Y);
            }
        }
        auto s = product(l, r, K, K, 6 * COUNT);
        for (int i = 0; i < K; ++i) for (int j = 0; j < K; ++j)
            write((q[i * K + j] + q[j * K + i] + s[i * K + j] + s[j * K + i]) * 0.5, size_t(i) * K + j, Q, Qr);
        return 1;
    } catch (...) { return 0; }
}

static int slot(std::initializer_list<int> v) {  // index of a monomial of degree at most four in k<=16 variables
    int s[4] = {0, 0, 0, 0}, n = 0;
    for (int x : v) s[n++] = x + 1;
    std::sort(s, s + 4);
    return ((s[0] * 17 + s[1]) * 17 + s[2]) * 17 + s[3];
}

// With z_i=sigma_i y_i and e=(1, y_i, (2-delta_ij) y_i y_j) this rewrites
//   con + lin.z + z'Bz + C(z) + Q(z) - mu|z|^2 - (1-sum d_i y_i^2) y'Gy  =  e'Xe + q(z_0,...,z_{k-1})
// where X agrees with the proposal up to a correction. Lower triangles of the proposals are used. The coefficients of q are returned
// by monomials in y, indexed by slot.
extern "C" int assemble(int k, const double* sigma, const double* con, const double* lin, const double* B, const double* C, const double* Cr,
                        const double* Q, const double* Qr, double mu, const double* d, const double* gamma, const double* guess,
                        double* out, double* err, double* poly, double* perr) {
    try {
        need(std::fegetround() == FE_TONEAREST && k >= 1 && k <= 16 && mu >= 0);
        Ball third(1. / 3, eps), m(scalar(mu)), s[N];
        for (int i = 0; i < N; ++i) { s[i] = scalar(sigma[i]); need(sigma[i] > 0 && d[i] >= 0); }
        int id[N][N], ii[K], jj[K], h = 0;
        for (int i = 0; i < N; ++i) for (int j = i; j < N; ++j, ++h) { ii[h] = i; jj[h] = j; id[i][j] = id[j][i] = h; }
        vector<Ball> p(17 * 17 * 17 * 17);
        auto P = [&](int i, int j) { return scalar(guess[size_t(std::max(i, j)) * T + std::min(i, j)]); };
        auto G = [&](int i, int j) { return scalar(gamma[std::max(i, j) * N + std::min(i, j)]); };
        auto put = [&](Ball v, int i, int j) { write(v, size_t(i) * T + j, out, err); write(v, size_t(j) * T + i, out, err); };
        auto add = [&](std::initializer_list<int> v, Ball x) { int u = slot(v); p[u] = p[u] + x; };
        const double *cp = con, *lp = lin, *bp = B;
        put(P(0, 0), 0, 0); add({}, read(cp) - P(0, 0));
        for (int i = 0; i < N; ++i) {
            Ball v = read(lp) * s[i];
            if (i < k) { put(P(0, 1 + i), 0, 1 + i); add({i}, v - 2 * P(0, 1 + i)); } else put(v * 0.5, 0, 1 + i);
        }
        for (int u = 0; u < K; ++u) put(P(0, 1 + N + u), 0, 1 + N + u);
        for (int i = 0; i < N; ++i) for (int j = 0; j < N; ++j) {
            Ball v = read(bp) * s[i] * s[j];
            if (j > i) continue;
            v = v - G(i, j) - 2 * P(0, 1 + N + id[i][j]);
            if (i == j) v = v - m * s[i] * s[i];
            if (i < k) { put(P(1 + i, 1 + j), 1 + i, 1 + j); add({i, j}, (v - P(1 + i, 1 + j)) * (i == j ? 1. : 2.)); } else put(v, 1 + i, 1 + j);
        }
        vector<Ball> e(size_t(N) * K);
        for (int i = 0; i < N; ++i) for (int u = 0; u < K; ++u)
            e[i * K + u] = Ball(C[i * K + u], Cr[i * K + u]) * s[i] * s[ii[u]] * s[jj[u]] * 0.5 - P(1 + i, 1 + N + u);
        for (int i = 0; i < N; ++i) for (int u = 0; u < K; ++u) {
            int j = ii[u], l = jj[u]; Ball g = P(1 + i, 1 + N + u);
            if (i < k && l < k) { put(g, 1 + i, 1 + N + u); add({i, j, l}, e[i * K + u] * (j == l ? 2. : 4.)); }
            else put(g + third * (e[i * K + u] + e[j * K + id[i][l]] + e[l * K + id[i][j]]), 1 + i, 1 + N + u);
        }
        vector<Ball> f(size_t(K) * K);
        for (int u = 0; u < K; ++u) for (int v = 0; v <= u; ++v) {
            int i = ii[u], j = jj[u], a = ii[v], b = jj[v]; size_t r = size_t(u) * K + v;
            Ball q = Ball(Q[r], Qr[r]) * s[i] * s[j] * s[a] * s[b];
            if (a == b) q = q + G(i, j) * scalar(d[a]) * 0.5;
            if (i == j) q = q + G(a, b) * scalar(d[i]) * 0.5;
            f[r] = f[size_t(v) * K + u] = q - P(1 + N + u, 1 + N + v);
        }
        for (int u = 0; u < K; ++u) for (int v = 0; v <= u; ++v) {
            int i = ii[u], j = jj[u], a = ii[v], b = jj[v]; Ball g = P(1 + N + u, 1 + N + v); size_t r = size_t(u) * K + v;
            if (j < k && b < k) { put(g, 1 + N + u, 1 + N + v); add({i, j, a, b}, f[r] * ((i == j ? 1. : 2.) * (a == b ? 1. : 2.) * (u == v ? 1. : 2.))); }
            else put(g + third * (f[r] + f[size_t(id[i][a]) * K + id[j][b]] + f[size_t(id[i][b]) * K + id[j][a]]), 1 + N + u, 1 + N + v);
        }
        for (size_t u = 0; u < p.size(); ++u) write(p[u], u, poly, perr);
        return 1;
    } catch (...) { return 0; }
}

// Positive definiteness of the interval matrix out+-err: diagonal dominance of its difference to a Gram matrix. factor: upper triangular.
extern "C" int residual(const double* out, const double* err, const double* factor) {
    try {
        need(std::fegetround() == FE_TONEAREST);
        vector<Ball> L(size_t(T) * T);
        for (size_t i = 0; i < L.size(); ++i) L[i] = scalar(factor[i]);
        auto F = product(L, L, T, T, T);
        for (int i = 0; i < T; ++i) {
            double sum = 0, diagonal = 0;
            for (int j = 0; j < T; ++j) {
                size_t h = size_t(i) * T + j; Ball v = Ball(out[h], err[h]) - F[h]; v.validate();
                if (i == j) diagonal = v.x - v.e; else sum += abs(v.x) + v.e;
            }
            need(diagonal > (1 + 0x1p-36) * sum + 0x1p-900);
        }
        return 1;
    } catch (...) { return 0; }
}
}
