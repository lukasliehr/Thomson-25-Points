// Cover of the ball |w|<=K in R^7 by the sets where one of the proved quartic polynomials is positive.
// Input (binary, doubles): k, K, number of lines J, number of polynomials M, minimal half width (in units of K), threads,
//   A negative thread count stops every one of the top-level tasks at its first failure, for diagnosis.
//   J rows a_1..a_k b: points with a.w-b > sqrt(K^2-|w|^2) are excluded,
//   M blocks of tensors in t=w/K: c0, g[k], H[k][k], T3[k^3], T4[k^4] (symmetric; q=c0+g.t+t'Ht/2+T3/6+T4/24), lowered by their error bounds.
// Bounds on a box come from the Taylor polynomial at its centre. A margin of 1e-9 absorbs all rounding errors, since the sums of the
// absolute values of the terms are checked to be below 1e4.
#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <thread>
#include <vector>
constexpr int k = 7, k2 = 49, k3 = 343, k4 = 2401;
struct Poly { double c0, g[k], H[k2], T[k3], F[k4], sumF; };
struct Box { double c[k], h[k]; std::vector<int> live, lines; };
static double K, minwidth;
static bool quick;
static std::vector<Poly> poly;
static std::vector<std::array<double, k + 1>> line;
static std::atomic<long> boxes{0}, outside{0}, cut{0}, covered{0}, open_{0};
static std::vector<std::atomic<long>> used;
static std::mutex mu;
static std::vector<std::vector<double>> failures;
constexpr double margin = 1e-9;
struct Jet { double v, g[k], H[k2], T[k3]; };
static void jet(const Poly& p, const double* c, Jet& o) {
    double A3[k3] = {}, A2[k2] = {}, B2[k2] = {}, A1[k] = {}, B1[k] = {}, C1[k] = {};
    for (int d = 0; d < k; d++) { const double* f = p.F + d * k3; double x = c[d]; for (int i = 0; i < k3; i++) A3[i] += x * f[i]; }
    for (int d = 0; d < k; d++) { const double *f = A3 + d * k2, *e = p.T + d * k2; double x = c[d]; for (int i = 0; i < k2; i++) { A2[i] += x * f[i]; B2[i] += x * e[i]; } }
    for (int d = 0; d < k; d++) { const double *f = A2 + d * k, *e = B2 + d * k, *b = p.H + d * k; double x = c[d]; for (int i = 0; i < k; i++) { A1[i] += x * f[i]; B1[i] += x * e[i]; C1[i] += x * b[i]; } }
    o.v = p.c0; for (int i = 0; i < k; i++) { o.v += c[i] * (p.g[i] + .5 * C1[i] + B1[i] / 6 + A1[i] / 24); o.g[i] = p.g[i] + C1[i] + .5 * B1[i] + A1[i] / 6; }
    for (int i = 0; i < k2; i++) o.H[i] = p.H[i] + B2[i] + .5 * A2[i];
    for (int i = 0; i < k3; i++) o.T[i] = p.T[i] + A3[i];
}
// Lower and upper bound on the box, and a measure of the variation in every direction. On a box that crosses the unit sphere the
// lower bound may also be that of q-m(1-|t|^2) with m>=0, since this is at most q inside the ball. With a line it is that of
// q-m g, where g(t)=sqrt(1-|t|^2)-(a.t-b/K) is nonnegative at every point that is not excluded. Being concave, g lies below its
// tangent plane at the center.
static void bounds(const Poly& p, const Box& b, bool edge, double& lo, double& hi, double* w, const std::array<double, k + 1>* ln = nullptr) {
    Jet j; jet(p, b.c, j);
    if (ln) {
        double r = 1, v = (*ln)[k] / K, g[k], a = 0, d = 0; for (int i = 0; i < k; i++) { r -= b.c[i] * b.c[i]; v -= (*ln)[i] * b.c[i]; }
        if (r > 1e-6) {
            r = std::sqrt(r); v += r + 1e-12; for (int i = 0; i < k; i++) { g[i] = -b.c[i] / r - (*ln)[i]; a += g[i] * g[i]; d += g[i] * j.g[i]; }
            double m = std::max(0., d / a); if (m > 100) m = 0; j.v -= m * v; for (int i = 0; i < k; i++) j.g[i] -= m * g[i];
        }
    } else if (edge) {
        double r = 0, d = 0; for (int i = 0; i < k; i++) { r += b.c[i] * b.c[i]; d += j.g[i] * b.c[i]; }
        double m = std::max(0., -d / (2 * r)); if (m > 100) m = 0; j.v -= m * (1 - r); for (int i = 0; i < k; i++) { j.g[i] += 2 * m * b.c[i]; j.H[i * k + i] += 2 * m; }
    }
    double s1 = 0, s2 = 0, up = 0, down = 0, s3 = 0, mx = 0; for (double x : b.h) mx = std::max(mx, x);
    for (int i = 0; i < k; i++) { double t = std::fabs(j.g[i]) * b.h[i], u = 0; s1 += t; for (int l = 0; l < k; l++) if (l != i) u += std::fabs(j.H[i * k + l]) * b.h[l]; double d = .5 * j.H[i * k + i] * b.h[i] * b.h[i]; if (d > 0) up += d; else down -= d; s2 += .5 * u * b.h[i]; w[i] = t + u * b.h[i] + std::fabs(d); }
    for (int i = 0; i < k; i++) { double t = 0; for (int l = 0; l < k; l++) { double u = 0; const double* q = j.T + (i * k + l) * k; for (int m = 0; m < k; m++) u += std::fabs(q[m]) * b.h[m]; t += u * b.h[l]; } s3 += t * b.h[i]; }
    double r = s1 + s2 + s3 / 6 + p.sumF * mx * mx * mx * mx / 24 + margin; lo = j.v - r - down; hi = j.v + r + up;
}
static void work(std::vector<Box> st) {
    double w[k], best[k];
    while (!st.empty() && open_ < 400) {  // a failed cover need not be completed
        Box b = std::move(st.back()); st.pop_back(); boxes++;
        double q = 0, far = 0; for (int i = 0; i < k; i++) { double x = std::max(0., std::fabs(b.c[i]) - b.h[i]), y = std::fabs(b.c[i]) + b.h[i]; q += x * x; far += y * y; }
        if (q > 1 + 1e-12) { outside++; continue; }
        double smax = K * std::sqrt(std::max(0., 1 - q)) + 1e-12; bool gone = false; std::vector<int> ln; int near = -1; double strongest = -.35 * smax;
        for (int j : b.lines) { double v = -line[j][k], r = 0; for (int i = 0; i < k; i++) { v += line[j][i] * b.c[i] * K; r += std::fabs(line[j][i]) * b.h[i] * K; } if (v - r - 1e-12 > smax) { gone = true; break; } if (v + r > 0) ln.push_back(j); if (v > strongest) { strongest = v; near = j; } }
        if (gone) { cut++; continue; }
        std::vector<int> live; double top = -1e300; int at = -1;
        for (int m : b.live) { double lo, hi; bounds(poly[m], b, false, lo, hi, w); if (lo <= 0 && far > 1) { double l2, h2, w2[k]; bounds(poly[m], b, true, l2, h2, w2); if (l2 > lo) { lo = l2; std::copy(w2, w2 + k, w); } }
            if (lo <= 0 && hi > 0 && near >= 0) { double l2, h2, w2[k]; bounds(poly[m], b, false, l2, h2, w2, &line[near]); if (l2 > lo) { lo = l2; std::copy(w2, w2 + k, w); } }
            if (lo > 0) { gone = true; used[m]++; if (m != b.live[0]) std::swap(live.empty() ? b.live[0] : live[0], b.live[0]); break; } if (hi > 0) { live.push_back(m); if (lo > top) { top = lo; at = m; std::copy(w, w + k, best); std::swap(live.back(), live.front()); } } }
        (void)at; if (gone) { covered++; continue; }
        double mx = 0; for (double x : b.h) mx = std::max(mx, x);
        if (live.empty() || mx < minwidth) { open_++; std::lock_guard<std::mutex> l(mu); if (failures.size() < 20000) { std::vector<double> f(b.c, b.c + k); f.push_back(mx); f.push_back(live.empty()); failures.push_back(f); } if (quick) return; continue; }
        int s = 0; double g = -1; for (int i = 0; i < k; i++) if (best[i] + 1e-3 * b.h[i] > g && b.h[i] >= .25 * mx) { g = best[i] + 1e-3 * b.h[i]; s = i; }
        b.live = live; b.lines = ln; b.h[s] *= .5; Box c = b; c.c[s] -= b.h[s]; b.c[s] += b.h[s]; st.push_back(std::move(b)); st.push_back(std::move(c));
    }
}
int main(int argc, char** argv) {
    if (argc != 3) return 2; FILE* f = fopen(argv[1], "rb"); double hd[6]; if (!f || fread(hd, 8, 6, f) != 6 || hd[0] != k) return 3; K = hd[1]; int J = hd[2], M = hd[3], th = std::abs(hd[5]); quick = hd[5] < 0; minwidth = hd[4];
    line.resize(J); for (auto& l : line) if (fread(l.data(), 8, k + 1, f) != k + 1) return 3;
    poly.resize(M); for (auto& p : poly) { size_t n = fread(&p.c0, 8, 1, f) + fread(p.g, 8, k, f) + fread(p.H, 8, k2, f) + fread(p.T, 8, k3, f) + fread(p.F, 8, k4, f); if (n != 1 + k + k2 + k3 + k4) return 3; p.sumF = 0; double s = std::fabs(p.c0); for (double x : p.F) p.sumF += std::fabs(x); for (double x : p.g) s += std::fabs(x); for (double x : p.H) s += std::fabs(x); for (double x : p.T) s += std::fabs(x); if (!(s + p.sumF < 1e4)) return 4; }
    used = std::vector<std::atomic<long>>(M); std::vector<Box> todo(1); for (int i = 0; i < k; i++) { todo[0].c[i] = 0; todo[0].h[i] = 1; } for (int m = 0; m < M; m++) todo[0].live.push_back(m); for (int j = 0; j < J; j++) todo[0].lines.push_back(j);
    for (int lev = 0; lev < 14; lev++) { std::vector<Box> n; for (auto& b : todo) { int s = lev % k; Box x = b, y = b; x.h[s] *= .5; y.h[s] *= .5; x.c[s] -= x.h[s]; y.c[s] += y.h[s]; n.push_back(x); n.push_back(y); } todo.swap(n); }
    std::atomic<size_t> next{0}; std::vector<std::thread> ts; for (int t = 0; t < th; t++) ts.emplace_back([&] { for (size_t i; (i = next++) < todo.size();) work({todo[i]}); }); for (auto& t : ts) t.join();
    printf("boxes %ld outside %ld lines %ld covered %ld open %ld\n", boxes.load(), outside.load(), cut.load(), covered.load(), open_.load()); printf("used"); for (auto& u : used) printf(" %ld", u.load()); printf("\n");
    FILE* o = fopen(argv[2], "wb"); for (auto& v : failures) fwrite(v.data(), 8, v.size(), o); fclose(o); return open_ ? 1 : 0;
}
