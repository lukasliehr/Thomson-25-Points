#include "verify.h"
static rig::Table data_table;
#include <fstream>
#include <random>
#include <chrono>
#ifndef RANK
#define RANK 8
#endif
constexpr int R = RANK, DY = N * R * L, DL = DY + N, DM = DL + 1, D = DM + 5 * E;
constexpr int WARN = 8;
using Vec = array<float, D>;
using Row = array<float, L + 1>;
inline float dot(const Vec &a, const Vec &b) {
  float t = 0;
  for (int i = 0; i < D; i++)
    t += a[i] * b[i];
  return t;
}
inline void axpy(Vec &dst, float alpha, const Vec &src) {
  for (int i = 0; i < D; i++)
    dst[i] += alpha * src[i];
}
inline float dexp(float x) { // numeric search only
  float y = max(0.f, 1.f + x * (1.f / 64));
  y *= y;
  y *= y;
  y *= y;
  y *= y;
  y *= y;
  y *= y;
  return y;
}
struct Sample {
  float d, p[8]; // P_l, -1/d
  Sample(double a) : d(a) {
    double x = 1 - .5 * a * a, t = x, s = 1;
    for (int l = 1; l <= L; l++) {
      p[l - 1] = t;
      double h = ((2 * l + 1) * x * t - l * s) / (l + 1);
      s = t;
      t = h;
    }
    p[7] = -1 / a;
  }
};
constexpr int MAXG = 96;
struct Points {
  int n = 0;
  float p[8][MAXG];
  void add(double d) {
    Sample s(d);
    for (int l = 0; l < 8; l++)
      p[l][n] = s.p[l];
    n++;
  }
};
constexpr int FT = 40, MAXSEL = 160;
struct Node {
  float w[FT]{};
  Node(double a, double b, double c) {
    double x[3] = {a, b, c}, s[3];
    for (int j = 0; j < 3; j++) {
      double d = x[j], e = x[(j + 1) % 3], f = x[(j + 2) % 3], t = d - .75;
      Sample y(d);
      for (int l = 0; l < 7; l++)
        w[7 * j + l] = .5 * y.p[l];
      w[39] += .5 * y.p[7];
      s[j] = asin((e * e + f * f - d * d) / (e * f * sqrt(4 - d * d)));
      w[24 + 5 * j] = s[j];
      w[25 + 5 * j] = s[j] * 5 * max(0., d - .83);
      w[26 + 5 * j] = s[j] * 5 * max(0., d - 1);
      w[27 + 5 * j] = t;
      w[28 + 5 * j] = t * t;
    }
    for (int j = 0; j < 3; j++)
      w[21 + j] = s[(j + 1) % 3] + s[(j + 2) % 3];
  }
};
struct Table {
  int n = 0;
  alignas(64) float v[FT][MAXSEL];
  void add(const Node &row) {
    assert(n < MAXSEL);
    for (int l = 0; l < FT; l++)
      v[l][n] = row.w[l];
    n++;
  }
};
struct Wide {
  int n = 0;
  vector<float> a[40], val;
  void make(const vector<Node> &nodes) {
    n = nodes.size();
    for (int l = 0; l < 40; l++) {
      a[l].resize(n);
      for (int i = 0; i < n; i++)
        a[l][i] = nodes[i].w[l];
    }
    val.resize(n);
  }
  void scores(const float *row) {
    float *out = val.data();
    copy(a[39].begin(), a[39].end(), out);
    for (int l = 0; l < 39; l++) {
      const float *__restrict__ t = a[l].data();
      float c = row[l];
      for (int i = 0; i < n; i++)
        out[i] += t[i] * c;
    }
  }
};
struct Grid {
  Wide wide;
  vector<Node> nodes;
  Points grid[4];
  int levels;
  void make(vector<double> x, int nz, double rlim) {
    levels = x.size();
    for (double a : x)
      for (double b : x)
        for (double c : x) {
          double r = a * b * c / sqrt(max(1.e-12, 4 * b * b * c * c - pow(b * b + c * c - a * a, 2)));
          if (r <= rlim)
            nodes.emplace_back(a, b, c);
          else if (levels > 10 && r < .64 && min({a, b, c}) * .607 / r > .5838)
            nodes.emplace_back(a * .607 / r, b * .607 / r, c * .607 / r);
        }
    wide.make(nodes);
    for (int k = 0; k < 4; k++) {
      const double limits[4] = {.925, 1.2, 1.5, 1.75};
      double lo = limits[k];
      for (int i = 0; i < nz; i++) {
        double u = double(i) / (nz - 1);
        grid[k].add(2 - (2 - lo) * pow(1 - u, 1.3));
      }
    }
  }
} coarse, medium, valid;
template <class T> void clear(T &t) { t = {}; }
struct Params {
  float t[8][N][R], lam[N], m[E][5];
};
struct Solver {
  Graph G;
  float scale[D];
  Vec x;
  // current objective
  Points *grid;
  Table *table;
  int nf;
  Params par;
  Row coef[E + NE];
  alignas(64) float face[F][FT];
  float wlam = .12, sv = .04, sm = .08;
  int evals = 0;
  void init(float shift = 0, int seed = 42) {
    mt19937 gen(seed);
    normal_distribution<float> rnd;
    const float first[] = {.819316, .691215, .562342, .435317, .315180, .203317, .106896};
    const float target[] = {.778, .625, .479, .341, .22, .115, .039};
    for (int l = 0; l < L; l++)
      for (int i = 0; i < N; i++)
        for (int r = 0; r < R; r++) {
          int u = (l * N + i) * R + r;
          scale[u] = r ? 1 : .035f / first[l];
          x[u] = (r ? .012f * rnd(gen) : first[l] + shift * (target[l] - first[l])) / scale[u];
        }
    for (int i = 0; i < N; i++) {
      scale[DY + i] = sv;
      x[DY + i] = -shift * .022f * (G.degree[i] - 5.5f) / sv;
    }
    scale[DL] = wlam;
    x[DL] = -.63f * shift / wlam;
    for (int i = DM; i < D; i++) {
      scale[i] = sm;
      x[i] = ((i - DM) % 5 == 1 ? shift * .04f : 0) / sm;
    }
  }
  void features(const Vec &v) {
    for (int l = 0; l < L; l++)
      for (int i = 0; i < N; i++)
        for (int r = 0; r < R; r++) {
          int u = (l * N + i) * R + r;
          par.t[l][i][r] = scale[u] * v[u];
        }
    for (int i = 0; i < N; i++)
      par.lam[i] = sv * v[DY + i] + wlam * v[DL];
    for (int e = 0; e < E; e++)
      for (int j = 0; j < 5; j++) {
        float m = sm * v[DM + 5 * e + j];
        par.m[e][j] = j < 3 ? max(0.f, m) : m;
      }
    for (int e = 0; e < E + NE; e++) {
      auto p = e < E ? G.edge[e] : G.other[e - E];
      for (int l = 0; l < L; l++) {
        float y = 0;
        for (int r = 0; r < R; r++)
          y += par.t[l][p.i][r] * par.t[l][p.j][r];
        coef[e][l] = y;
      }
      coef[e][7] = 1;
    }
    for (int f = 0; f < F; f++) {
      auto &a = G.face[f];
      for (int j = 0; j < 3; j++) {
        int e = a.e[j];
        for (int l = 0; l < L; l++)
          face[f][7 * j + l] = coef[e][l];
        face[f][21 + j] = par.lam[a.i[j]];
        for (int z = 0; z < 5; z++)
          face[f][24 + 5 * j + z] = par.m[e][z] * (z < 3 ? 1 : a.sign[j]);
      }
      face[f][39] = 1;
    }
  }
  void active(Grid &g, int add) {
    features(x);
    for (int f = 0; f < F; f++) {
      g.wide.scores(face[f]);
      float best[64];
      int which[64]{};
      fill_n(best, add, -1e9f);
      for (int i = 0; i < (int)g.nodes.size(); i++) {
        float t = g.wide.val[i];
        if (t <= best[0])
          continue;
        int h = 0;
        while (h + 1 < add && t > best[h + 1]) {
          best[h] = best[h + 1];
          which[h] = which[h + 1];
          h++;
        }
        best[h] = t;
        which[h] = i;
      }
      for (int i = 0; i < add; i++)
        table[f].add(g.nodes[which[i]]);
    }
  }
  double fine(Grid &g) {
    features(x);
    double val = 0;
    for (int f = 0; f < F; f++) {
      g.wide.scores(face[f]);
      val += *max_element(g.wide.val.begin(), g.wide.val.end());
    }
    for (int i = 0; i < N; i++)
      val -= 2 * M_PI * par.lam[i];
    for (int u = 0; u < DY; u++) {
      float t = x[u] * scale[u];
      val += .5 * double(t) * t;
    }
    for (int e = 0; e < NE; e++) {
      auto &B = g.grid[min(G.other[e].d, 5) - 2];
      float mx = -1e9f;
      for (int i = 0; i < B.n; i++) {
        float t = B.p[7][i];
        for (int l = 0; l < L; l++)
          t += B.p[l][i] * coef[E + e][l];
        mx = max(t, mx);
      }
      val += mx;
    }
    return -val - U;
  }
  template <int n, int H, int W>
  inline static double local(float (&a)[H][W], const float *row, float sig, float *grad) {
    alignas(64) float u[n];
    for (int i = 0; i < n; i++)
      u[i] = a[H - 1][i];
    for (int j = 0; j < H - 1; j++) {
      float c = row[j];
      for (int i = 0; i < n; i++)
        u[i] += a[j][i] * c;
    }
    float M = u[0];
    for (int i = 1; i < n; i++)
      M = max(M, u[i]);
    if (sig == 0)
      return M;
    float sum = 0;
    for (int i = 0; i < n; i++) {
      u[i] = dexp((u[i] - M) / sig);
      sum += u[i];
    }
    for (int j = 0; j < H - 1; j++) {
      float z = 0;
      for (int i = 0; i < n; i++)
        z += u[i] * a[j][i];
      grad[j] = z / sum;
    }
    return M + sig * logf(sum);
  }
  double eval(const Vec &v, Vec &g, float sig) {
    evals++;
    features(v);
    double val = 0;
    Row gr[E + NE] = {};
    for (int i = 0; i < NE; i++) {
      auto &B = grid[min(G.other[i].d, 5) - 2];
      val += local<64>(B.p, coef[E + i].data(), sig, gr[E + i].data());
    }
    float dl[N], dm[E][5] = {};
    for (int i = 0; i < N; i++)
      dl[i] = -2 * M_PI;
    for (int f = 0; f < F; f++) {
      Table &t = table[nf ? f : 0];
      float grad[FT];
      if (!nf)
        val += local<96>(t.v, face[f], sig, grad);
      else if (t.n == 16)
        val += local<16>(t.v, face[f], sig, grad);
      else if (t.n == 32)
        val += local<32>(t.v, face[f], sig, grad);
      else if (t.n == 112)
        val += local<112>(t.v, face[f], sig, grad);
      else if (t.n == 128)
        val += local<128>(t.v, face[f], sig, grad);
      else
        val += local<160>(t.v, face[f], sig, grad);
      if (!sig)
        continue;
      auto &a = G.face[f];
      for (int j = 0; j < 3; j++) {
        int i = a.i[j], e = a.e[j];
        dl[i] += grad[21 + j];
        for (int l = 0; l < L; l++)
          gr[e][l] += grad[7 * j + l];
        for (int z = 0; z < 5; z++)
          dm[e][z] += grad[24 + 5 * j + z] * (z < 3 ? 1 : a.sign[j]);
      }
    }
    for (int i = 0; i < N; i++)
      val -= 2 * M_PI * par.lam[i];
    for (int u = 0; u < DY; u++) {
      float t = v[u] * scale[u];
      g[u] = t;
      val += .5 * double(t) * t;
    }
    if (!sig)
      return val;
    for (int e = 0; e < NE + E; e++) {
      auto p = e < E ? G.edge[e] : G.other[e - E];
      for (int l = 0; l < L; l++) {
        float c = gr[e][l];
        int a = (l * N + p.i) * R, b = (l * N + p.j) * R;
        for (int r = 0; r < R; r++) {
          g[a + r] += par.t[l][p.j][r] * c;
          g[b + r] += par.t[l][p.i][r] * c;
        }
      }
    }
    for (int u = 0; u < DY; u++)
      g[u] *= scale[u];
    float s = 0;
    for (int i = 0; i < N; i++) {
      s += dl[i];
      g[DY + i] = sv * dl[i];
    }
    g[DL] = wlam * s;
    for (int e = 0; e < E; e++)
      for (int z = 0; z < 5; z++) {
        int u = DM + 5 * e + z;
        g[u] = (z < 3 && v[u] <= 0 && dm[e][z] > 0) ? 0 : sm * dm[e][z];
      }
    return val;
  }
  double fit(float sig, int steps) {
    constexpr int M = 6;
    Vec g, d, trial, gt;
    struct Curv {
      Vec s, y;
      float rho, alpha;
    };
    Curv hist[M];
    int head = 0, used = 0;
    float scaling = .002;
    double v = eval(x, g, sig);
    for (int it = 0; it < steps; it++) {
      d = g;
      for (int j = 0; j < used; j++) {
        Curv &h = hist[(head + M - 1 - j) % M];
        h.alpha = h.rho * dot(d, h.s);
        axpy(d, -h.alpha, h.y);
      }
      for (int k = 0; k < D; k++)
        d[k] *= scaling;
      for (int j = used - 1; j >= 0; j--) {
        Curv &h = hist[(head + M - 1 - j) % M];
        float b = h.rho * dot(d, h.y);
        axpy(d, h.alpha - b, h.s);
      }
      float step = 1.f;
      double w = 0;
      for (int ls = 0; ls < 10; ls++) {
        for (int k = 0; k < D; k++)
          trial[k] = x[k] - step * d[k];
        for (int k = DM; k < D; k += 5)
          for (int z = 0; z < 3; z++)
            trial[k + z] = max(0.f, trial[k + z]);
        w = eval(trial, gt, sig);
        if (w <= v + 1.e-6 || ls == 9)
          break;
        step *= .4;
      }
      Curv &h = hist[head];
      for (int k = 0; k < D; k++) {
        h.s[k] = trial[k] - x[k];
        h.y[k] = gt[k] - g[k];
      }
      float den = dot(h.s, h.y);
      if (den > 1.e-13) {
        scaling = den / dot(h.y, h.y);
        h.rho = 1 / den;
        head = (head + 1) % M;
        used = min(used + 1, M);
      } else {
        used = 0;
        scaling = .0002;
      }
      x = trial;
      v = w;
      g = gt;
    }
    return -v - U;
  }
};
static Solver py;
static Table tables[F];
static double ms() { return 1000. * clock() / CLOCKS_PER_SEC; }
int main(int argc, char **argv) {
  if (argc < 2)
    return 1;
  data_table.read("table.bin");
  int count = argc > 2 ? atoi(argv[2]) : 2;
  float shift = argc > 3 ? atof(argv[3]) : 0;
  int steps = argc > 4 ? atoi(argv[4]) : 100;
  int depth = argc > 5 ? atoi(argv[5]) : 1;
  coarse.make({.584, .712, .83, 1.0, 1.175}, 64, .607);
  vector<double> a;
  for (int i = 0; i <= 14; i++)
    a.push_back(.5838 + .5912 * i / 14);
  medium.make(a, 56, .611);
  Table init{};
  for (auto &n : coarse.nodes)
    init.add(n);
  if (init.n > 96)
    abort();
  for (int i = 0; init.n < 96; i++)
    init.add(coarse.nodes[i]);
  if (depth > 0) {
    a.clear();
    for (int i = 0; i <= 30; i++)
      a.push_back(.58 + .02 * i);
    valid.make(a, 96, .607);
  }
  fprintf(stderr, "grid %zu %zu %zu\n", coarse.nodes.size(), medium.nodes.size(), valid.nodes.size());
  ifstream f(argv[1]);
  string word;
  int id;
  while (count-- && f >> id >> word) {
    double begin = ms();
    if (!py.G.parse(word))
      abort();
    py.init(shift);
    py.evals = 0;
    py.nf = 0;
    py.table = tables;
    py.grid = coarse.grid;
    for (int j = 0; j < FT; j++)
      copy(init.v[j], init.v[j] + init.n, tables[0].v[j]);
    tables[0].n = init.n;
    double st1 = py.fit(.0005, steps / 2), st2 = py.fit(.00015, steps / 2);
    double t1 = ms();
    for (int i = 0; i < F; i++)
      tables[i] = init;
    py.nf = 1;
    py.grid = coarse.grid;
    for (int i = 0; i < 4; i++) {
      py.active(medium, 16);
      if (i == 2)
        for (int f = 0; f < F; f++)
          for (int l = 0; l < FT; l++)
            for (int j = 144; j < 160; j++)
              tables[f].v[l][j] = tables[f].v[l][j - 16];
      py.fit(.00012 * pow(.5, i), steps / 3);
    }
    double t2 = ms();
    double result = 0;
    py.grid = valid.grid;
    if (depth > 0) {
      for (int i = 0; i < F; i++)
        tables[i].n = 0;
      result = py.fine(valid);
    }
    double t3 = ms();
    rig::Witness w{};
    py.features(py.x);
    for (int l = 0; l < L; l++)
      for (int i = 0; i < N; i++)
        for (int r = 0; r < R; r++)
          w.y[l][i][r] = lrintf(rig::S * py.par.t[l][i][r]);
    for (int i = 0; i < N; i++)
      w.lambda[i] = lrintf(rig::S * py.par.lam[i]);
    for (int e = 0; e < E; e++)
      for (int j = 0; j < 5; j++)
        w.price[e][j] = lrintf(rig::S * py.par.m[e][j]);
    auto bi = rig::bound(data_table, py.G, w);
    if (argc > 6) {
      ofstream out(string(argv[6]) + to_string(id), ios::binary);
      out.write((char *)&w, sizeof w);
    }
    printf("%d %d %.5f %.5f %.5f %.5f %.3f %.3f %.3f %.3f\n", id, py.evals, st1, st2, result,
           double(bi) / rig::D - U, t1 - begin, t2 - t1, t3 - t2, ms() - t3);
    fflush(stdout);
  }
}
