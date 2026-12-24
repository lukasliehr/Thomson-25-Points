// Discovery only. Alternating projections for the matrices of certify.cpp.
//
// In scaled coordinates y the comparison polynomial p is rewritten as
//   p - sum_j lambda_j l_j - mu (sum_i c_i y_i^2 - g) - (1 - sum_i d_i y_i^2) y'G y  =  e'M e + (polynomial in y_1..y_k)
// with e = (h0, h1 y_i, r_ij y_i y_j), r_ij = 1 or sqrt 2. The cone condition is M, G >= margin, lambda, mu >= 0. The affine condition
// concerns all monomials containing one of the last coordinates. A linear cost acts on the explicit block of M, on G, lambda and mu.
// Few eigenvalues of M are raised in a step, so their space is followed by a block iteration after the first steps.
#include <algorithm>
#include <cmath>
#include <random>
#include <vector>

extern "C" {
void dgemm_(const char*, const char*, const int*, const int*, const int*, const double*, const double*, const int*, const double*,
            const int*, const double*, double*, const int*);
void dsyrk_(const char*, const char*, const int*, const int*, const double*, const double*, const int*, const double*, double*, const int*);
void dsyevd_(const char*, const char*, const int*, double*, const int*, double*, double*, const int*, int*, const int*, int*);
}
using std::vector;
constexpr int N = 47, K = 1128, T = 1 + N + K;
static const double root2 = std::sqrt(2.);

static void eigen(int m, double* a, double* w) {  // eigenvectors replace the columns of a
    static thread_local vector<double> work;
    static thread_local vector<int> iwork;
    int lw = -1, li = -1, info, i;
    double d;
    dsyevd_("V", "L", &m, a, &m, w, &d, &lw, &i, &li, &info);
    work.resize(std::max<size_t>(work.size(), lw = int(d) + 1));
    iwork.resize(std::max<size_t>(iwork.size(), li = i));
    dsyevd_("V", "L", &m, a, &m, w, work.data(), &lw, iwork.data(), &li, &info);
}
static void multiply(char ta, char tb, int m, int n, int k, double s, const double* a, int la, const double* b, int lb, double t, double* c, int lc) {
    dgemm_(&ta, &tb, &m, &n, &k, &s, a, &la, b, &lb, &t, c, &lc);
}

struct Problem {
    struct Quartic {
        int at[3];         // the three positions (first pair)*K + second pair
        double r[3];       // products of the scaling factors
        double value;      // coefficient of the symmetric form of p
        bool free, repeated;
        unsigned char v[4];
    };
    struct Cubic {
        int row[3], pair[3];
        double r[3], value;
        bool free;
    };
    int k, lines;
    double h0, h1, quad;  // quad = h1^4+2 h0^2
    int id[N][N];
    double r[K];
    vector<double> B, lin, normal, d, c, diagonal, fixed, line, inverse;
    vector<Quartic> quartic;
    vector<Cubic> cubic;
    vector<double> defect;
    vector<int> index;
    bool freeze = false;  // keep lambda and mu
    // subspace of the raised eigenvalues
    vector<double> basis;
    int size = 0;
    std::mt19937_64 random{1};

    int find(int a, int b, int e, int f) const {
        int s[4] = {a, b, e, f};
        std::sort(s, s + 4);
        return index[((s[0] * N + s[1]) * N + s[2]) * N + s[3]];
    }
    double mixed(const double* G, const unsigned char* v) const {  // symmetric form of (y'Gy)(sum d y^2)
        int i = v[0], j = v[1], a = v[2], b = v[3];
        double s = 0;
        auto add = [&](int p, int q, int x, int y) { if (x == y) s += G[p * N + q] * d[x]; };
        add(i, j, a, b); add(a, b, i, j); add(i, a, j, b); add(j, b, i, a); add(i, b, j, a); add(j, a, i, b);
        return s / 6;
    }
};

// B: 47x47, C: 47x1128 and Q: 1128x1128 in the basis e without h0, h1. normal: (47-k) x lines, the last coordinates of the lines.
// diagonal: inverse of the normal equations for the diagonal of G and mu, fixed: the same without mu, line: inverse for lambda,
// inverse: reciprocal weights for the other entries of G.
extern "C" void* create(const double* B, const double* C, const double* Q, const double* lin, const double* normal, const double* d, const double* c,
                        const double* diagonal, const double* fixed, const double* line, const double* inverse, int lines, int k, double h0, double h1) {
    auto* p = new Problem;
    p->k = k; p->lines = lines; p->h0 = h0; p->h1 = h1; p->quad = h1 * h1 * h1 * h1 + 2 * h0 * h0;
    int n = 0;
    for (int i = 0; i < N; i++) for (int j = i; j < N; j++, n++) { p->id[i][j] = p->id[j][i] = n; p->r[n] = i == j ? 1 : root2; }
    p->B.assign(B, B + N * N); p->lin.assign(lin, lin + N); p->normal.assign(normal, normal + (N - k) * lines);
    p->d.assign(d, d + N); p->c.assign(c, c + N); p->diagonal.assign(diagonal, diagonal + (N + 1) * (N + 1));
    p->fixed.assign(fixed, fixed + N * N); p->line.assign(line, line + lines * lines); p->inverse.assign(inverse, inverse + N * N);
    p->index.assign(N * N * N * N, -1);
    for (int i = 0; i < N; i++) for (int j = i; j < N; j++) for (int a = j; a < N; a++) for (int b = a; b < N; b++) {
        Problem::Quartic q;
        int pairs[3][2] = {{p->id[i][j], p->id[a][b]}, {p->id[i][a], p->id[j][b]}, {p->id[i][b], p->id[j][a]}};
        q.value = 0;
        for (int s = 0; s < 3; s++) {
            q.at[s] = pairs[s][0] * K + pairs[s][1];
            q.r[s] = p->r[pairs[s][0]] * p->r[pairs[s][1]];
            q.value += (Q[q.at[s]] + Q[pairs[s][1] * K + pairs[s][0]]) / q.r[s] / 6;
        }
        q.free = b < k; q.repeated = i == j || j == a || a == b;
        q.v[0] = i; q.v[1] = j; q.v[2] = a; q.v[3] = b;
        p->index[((i * N + j) * N + a) * N + b] = p->quartic.size();
        p->quartic.push_back(q);
    }
    p->defect.resize(p->quartic.size());
    for (int i = 0; i < N; i++) for (int j = i; j < N; j++) for (int a = j; a < N; a++) {
        Problem::Cubic q;
        int s[3][3] = {{i, j, a}, {j, i, a}, {a, i, j}};
        q.value = 0; q.free = a < k;
        for (int u = 0; u < 3; u++) {
            q.row[u] = s[u][0]; q.pair[u] = p->id[s[u][1]][s[u][2]]; q.r[u] = p->r[q.pair[u]];
            q.value += C[q.row[u] * K + q.pair[u]] / q.r[u] / 6 / h1;
        }
        p->cubic.push_back(q);
    }
    return p;
}
extern "C" void destroy(void* p) { delete (Problem*)p; }
extern "C" void freeze(void* p, int on) { ((Problem*)p)->freeze = on; }

// Nearest point satisfying the affine condition. multipliers: lambda followed by mu.
extern "C" void affine(void* handle, double* M, double* G, double* multipliers) {
    Problem& p = *(Problem*)handle;
    const int k = p.k, last = N - k, n = p.lines;
    const double h0 = p.h0, h1 = p.h1;
    auto m = [&](int i, int j) -> double& { return M[size_t(i) * T + j]; };
    auto pair = [&](int u, int v) -> double& { return M[size_t(1 + N + u) * T + 1 + N + v]; };
    double& mu = multipliers[n];
    // linear terms in the last coordinates
    if (!p.freeze) {
        vector<double> rhs(multipliers, multipliers + n);
        for (int i = 0; i < last; i++) {
            double e = m(0, 1 + k + i) / (h0 * h1) - .5 * p.lin[k + i] / (h0 * h0 * h1 * h1);
            for (int j = 0; j < n; j++) rhs[j] += p.normal[i * n + j] * e;
        }
        for (int a = 0; a < n; a++) { double s = 0; for (int b = 0; b < n; b++) s += p.line[a * n + b] * rhs[b]; multipliers[a] = s; }
    }
    for (int i = 0; i < last; i++) {
        double s = p.lin[k + i];
        for (int j = 0; j < n; j++) s += p.normal[i * n + j] * multipliers[j];
        m(0, 1 + k + i) = m(1 + k + i, 0) = .5 * s / (h0 * h1);
    }
    for (auto& q : p.cubic) if (!q.free) {
        double v = -q.value;
        for (int u = 0; u < 3; u++) v += m(1 + q.row[u], 1 + N + q.pair[u]) / q.r[u] / 3;
        for (int u = 0; u < 3; u++) {
            if (u && q.row[u] == q.row[u - 1] && q.pair[u] == q.pair[u - 1]) continue;
            double& x = m(1 + q.row[u], 1 + N + q.pair[u]);
            x -= v * q.r[u]; m(1 + N + q.pair[u], 1 + q.row[u]) = x;
        }
    }
    for (size_t a = 0; a < p.quartic.size(); a++) {
        auto& q = p.quartic[a];
        double v = -q.value;
        for (int s = 0; s < 3; s++) v += pair(q.at[s] / K, q.at[s] % K) / q.r[s] / 3;
        p.defect[a] = v;
    }
    // normal equations for G and mu
    vector<double> rest(N * N), rhs(N * N);
    for (int i = 0; i < N; i++) for (int j = i; j < N; j++) {
        double x = p.B[i * N + j] - h1 * h1 * m(1 + i, 1 + j) - (i == j ? 2 : root2) * h0 * m(0, 1 + N + p.id[i][j]), s = G[i * N + j];
        if (p.freeze && i == j && i >= k) x -= mu * p.c[i];
        for (int l = j < k ? k : 0; l < N; l++) s += p.defect[p.find(i, j, l, l)] * p.d[l];
        if (j >= k) s += x / p.quad;
        rest[i * N + j] = x; rhs[i * N + j] = s;
    }
    vector<double> right(N + 1), solution(N + 1);
    for (int i = 0; i < N; i++) right[i] = rhs[i * N + i];
    right[N] = mu;
    for (int i = k; i < N; i++) right[N] += p.c[i] * rest[i * N + i] / p.quad;
    const int w = p.freeze ? N : N + 1;
    const double* inverse = p.freeze ? p.fixed.data() : p.diagonal.data();
    for (int a = 0; a < w; a++) for (int b = 0; b < w; b++) solution[a] += inverse[a * w + b] * right[b];
    for (int i = 0; i < N; i++) for (int j = i; j < N; j++) G[i * N + j] = G[j * N + i] = i == j ? solution[i] : p.inverse[i * N + j] * rhs[i * N + j];
    if (!p.freeze) mu = solution[N];
    for (int i = 0; i < N; i++) for (int j = std::max(i, k); j < N; j++) {
        double s = rest[i * N + j] - G[i * N + j];
        if (i == j && !p.freeze) s -= mu * p.c[i];
        s /= p.quad;
        m(1 + i, 1 + j) += h1 * h1 * s; m(1 + j, 1 + i) = m(1 + i, 1 + j);
        int u = 1 + N + p.id[i][j];
        m(0, u) += h0 * (i == j ? 1 : root2) * s; m(u, 0) = m(0, u);
    }
    for (size_t a = 0; a < p.quartic.size(); a++) {
        auto& q = p.quartic[a];
        if (q.free) continue;
        double v = p.defect[a] - (q.repeated ? p.mixed(G, q.v) : 0);
        for (int s = 0; s < 3; s++) {
            int u = q.at[s] / K, x = q.at[s] % K;
            bool seen = false;
            for (int t = 0; t < s; t++) seen |= q.at[t] == q.at[s] || q.at[t] == x * K + u;
            if (seen) continue;
            pair(u, x) -= v * q.r[s]; pair(x, u) = pair(u, x);
        }
    }
}

// Raise the eigenvalues of X below margin to margin.
static void raise(Problem& p, vector<double>& X, double margin, bool complete) {
    vector<double> V, w;
    int n;
    if (complete || !p.size) {
        V = X; w.resize(T); eigen(T, V.data(), w.data());
        n = std::lower_bound(w.begin(), w.end(), margin) - w.begin();
        p.size = std::min(T, n + 40);
        p.basis.assign(V.begin(), V.begin() + size_t(p.size) * T);
    } else {
        // Rayleigh-Ritz on the old space, then on its span with the residuals and a few random vectors
        int s = p.size, z = s + 4;
        vector<double> W(size_t(s) * T), H(s * s), Y(size_t(s) * T);
        V.resize(size_t(s) * T); w.resize(s);
        multiply('N', 'N', T, s, T, 1, X.data(), T, p.basis.data(), T, 0, W.data(), T);
        multiply('T', 'N', s, s, T, 1, p.basis.data(), T, W.data(), T, 0, H.data(), s);
        eigen(s, H.data(), w.data());
        multiply('N', 'N', T, s, s, 1, p.basis.data(), T, H.data(), s, 0, V.data(), T);
        multiply('N', 'N', T, s, s, 1, W.data(), T, H.data(), s, 0, Y.data(), T);
        vector<double> R(size_t(z) * T);
        std::normal_distribution<double> normal;
        for (int j = 0; j < z; j++) {
            double norm = 1e-300, *x = &R[size_t(j) * T];
            for (int i = 0; i < T; i++) { x[i] = j < s ? Y[size_t(j) * T + i] - w[j] * V[size_t(j) * T + i] : normal(p.random); norm += x[i] * x[i]; }
            for (int i = 0; i < T; i++) x[i] /= std::sqrt(norm);
        }
        for (int pass = 0; pass < 2; pass++) {
            vector<double> S(size_t(s) * z), A(size_t(z) * z), e(z);
            multiply('T', 'N', s, z, T, 1, V.data(), T, R.data(), T, 0, S.data(), s);
            multiply('N', 'N', T, z, s, -1, V.data(), T, S.data(), s, 1, R.data(), T);
            multiply('T', 'N', z, z, T, 1, R.data(), T, R.data(), T, 0, A.data(), z);
            eigen(z, A.data(), e.data());
            int first = 0;
            while (e[first] < 1e-10 * e[z - 1]) first++;
            for (int j = first; j < z; j++) for (int i = 0; i < z; i++) A[size_t(j) * z + i] /= std::sqrt(e[j]);
            vector<double> Q(size_t(z - first) * T);
            multiply('N', 'N', T, z - first, z, 1, R.data(), T, &A[size_t(first) * z], z, 0, Q.data(), T);
            R.swap(Q); z -= first;
        }
        vector<double> XR(size_t(z) * T), A(size_t(s) * z), C(size_t(z) * z);
        multiply('N', 'N', T, z, T, 1, X.data(), T, R.data(), T, 0, XR.data(), T);
        multiply('T', 'N', s, z, T, 1, V.data(), T, XR.data(), T, 0, A.data(), s);
        multiply('T', 'N', z, z, T, 1, R.data(), T, XR.data(), T, 0, C.data(), z);
        int all = s + z;
        vector<double> big(size_t(all) * all), e(all);
        for (int j = 0; j < s; j++) big[size_t(j) * all + j] = w[j];
        for (int j = 0; j < z; j++) {
            for (int i = 0; i < s; i++) big[size_t(s + j) * all + i] = big[size_t(i) * all + s + j] = A[size_t(j) * s + i];
            for (int i = 0; i < z; i++) big[size_t(s + j) * all + s + i] = .5 * (C[size_t(j) * z + i] + C[size_t(i) * z + j]);
        }
        eigen(all, big.data(), e.data());
        n = std::lower_bound(e.begin(), e.end(), margin) - e.begin();
        p.size = std::min(all, std::max(n + 24, std::min(s, n + 48)));
        p.basis.assign(size_t(p.size) * T, 0);
        multiply('N', 'N', T, p.size, s, 1, V.data(), T, big.data(), all, 0, p.basis.data(), T);
        multiply('N', 'N', T, p.size, z, 1, R.data(), T, big.data() + s, all, 1, p.basis.data(), T);
        w.assign(e.begin(), e.begin() + n);
        V = p.basis;
    }
    if (n) {
        double one = 1;
        for (int j = 0; j < n; j++) for (int i = 0; i < T; i++) V[size_t(j) * T + i] *= std::sqrt(margin - w[j]);
        dsyrk_("L", "N", &(const int&)T, &n, &one, V.data(), &(const int&)T, &one, X.data(), &(const int&)T);
    }
    for (int i = 0; i < T; i++) for (int j = 0; j < i; j++) X[size_t(i) * T + j] = X[size_t(j) * T + i];
}

// State: M, G, multipliers and their scaled dual variables. weak: positions of the explicit monomials in e. cost_g: 47x47.
// complete: use full eigenvalue decompositions.
extern "C" void iterate(void* handle, double* M, double* G, double* m, double* dM, double* dG, double* dm, const int* weak, int count,
                        const double* cost, const double* cost_g, const double* cost_m, double step, double margin, int steps, int complete) {
    Problem& p = *(Problem*)handle;
    constexpr double relax = 1.6;
    const size_t all = size_t(T) * T;
    const int n = p.lines + 1;
    vector<double> X(all), Y(all), g(N * N), l(n);
    for (int it = 0; it < steps; it++) {
        for (size_t a = 0; a < all; a++) X[a] = M[a] - dM[a];
        for (int a = 0; a < count; a++) for (int b = 0; b < count; b++) X[size_t(weak[a]) * T + weak[b]] -= step * cost[a * count + b];
        raise(p, X, margin, complete);
        vector<double> A(N * N), Z(N * N), w(N);
        for (int a = 0; a < N * N; a++) A[a] = G[a] - dG[a] - step * cost_g[a];
        eigen(N, A.data(), w.data());
        for (int j = 0; j < N; j++) for (int i = 0; i < N; i++) Z[j * N + i] = A[j * N + i] * std::max(margin, w[j]);
        multiply('N', 'T', N, N, N, 1, Z.data(), N, A.data(), N, 0, g.data(), N);
        for (int j = 0; j < n; j++) l[j] = p.freeze ? m[j] : std::max(0., m[j] - dm[j] - step * cost_m[j]);
        // over-relaxed step to the affine set
        for (size_t a = 0; a < all; a++) { X[a] = relax * X[a] + (1 - relax) * M[a]; Y[a] = X[a] + dM[a]; }
        for (int a = 0; a < N * N; a++) { g[a] = relax * g[a] + (1 - relax) * G[a]; G[a] = g[a] + dG[a]; }
        if (!p.freeze) for (int j = 0; j < n; j++) { l[j] = relax * l[j] + (1 - relax) * m[j]; m[j] = l[j] + dm[j]; }
        affine(handle, Y.data(), G, m);
        for (size_t a = 0; a < all; a++) { dM[a] += X[a] - Y[a]; M[a] = Y[a]; }
        for (int a = 0; a < N * N; a++) dG[a] += g[a] - G[a];
        if (!p.freeze) for (int j = 0; j < n; j++) dm[j] += l[j] - m[j];
    }
}
