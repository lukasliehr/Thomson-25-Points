#pragma once
#include "graph.h"
#include <fstream>
#include <climits>
// Verified code works only with fixed point integers.
namespace rig {
using int64 = int64_t;
using i32 = int32_t;
#ifdef WIDE
constexpr int S = 1 << 22, Q = 1 << 25, M = 72, K = 61, VN = 230000, H = 16;
#else
constexpr int S = 1 << 18, Q = 1 << 23, M = 24, K = 25, VN = 16000, H = 8;
#endif
constexpr int degree = 2 * L + 1;
constexpr int64 D = int64(S) * Q;
inline void require(bool test) {
  if (!test) {
    fprintf(stderr, "invalid witness or table\n");
    abort();
  }
}
using Nonedge = array<i32, L + 1>;
using Side = array<i32, L + 3>;
using C10 = array<i32, 10>;
struct Witness {
  i32 y[L][N][H];
  i32 lambda[N], price[E][5];
};
struct Clip {
  i32 pos, neg, t;
};
struct Table {
  i32 nn, npos, ncross, pi;
  alignas(64) Nonedge pair[4][(degree + 1) * M];
  alignas(64) Side endpoints[K];
  alignas(64) Side diffs[K - 1][degree + 1];
  alignas(64) i32 basis[10][VN];
  alignas(64) i32 vi[3][VN];
  vector<Clip> clip;
  void read(const char *path) {
    ifstream f(path, ios::binary);
    auto get = [&]() {
      i32 a;
      require(bool(f.read((char *)&a, 4)));
      return a;
    };
    auto table = [&]() {
      i32 a = get();
      require(-8 * Q <= a && a <= 8 * Q);
      return a;
    };
    require(get() == Q && get() == M && get() == K);
    pi = table();
    require(pi > 0);
    for (auto &d : pair)
      for (auto &x : d)
        for (auto &y : x)
          y = table();
    for (auto &x : endpoints)
      for (auto &y : x)
        y = table();
    for (auto &b : diffs)
      for (auto &x : b)
        for (auto &y : x)
          y = table();
    nn = get();
    require(0 < nn && nn <= VN);
    for (int i = 0; i < nn; i++) {
      for (int j = 0; j < 3; j++) {
        vi[j][i] = get();
        require(0 <= vi[j][i] && vi[j][i] < K);
      }
      for (int j = 0; j < 10; j++)
        basis[j][i] = table();
    }
    npos = get();
    ncross = get();
    require(npos > 0 && npos <= nn && 0 <= ncross && ncross <= 100000);
    clip.resize(ncross);
    for (auto &c : clip) {
      c = {get(), get(), get()};
      require(0 <= c.pos && c.pos < npos && npos <= c.neg && c.neg < nn && 0 <= c.t && c.t <= 1024);
    }
    require(f.peek() == EOF);
  }
};
template <size_t k> inline int64 dot(const array<i32, k> &a, const array<i32, k> &b) {
  int64 r = 0;
  for (unsigned i = 0; i < k; i++)
    r += int64(a[i]) * b[i];
  return r;
}
template <size_t k> inline int64 slack(const array<i32, k> &v) {
  int64 t = 0;
  for (i32 x : v)
    if (x < 0)
      t -= 2 * x;
  return t;
}
inline int64 pairmax(const Nonedge *b, const Nonedge &v) {
  int64 high = INT64_MIN;
  for (int k = 0; k < M * (degree + 1); k++)
    high = max(high, dot(v, b[k]));
  return high + slack(v);
}
inline void side(const Table &a, const Side &v, int64 *result) {
  int64 err[K] = {};
  for (int k = 0; k < K - 1; k++) {
    int64 d = 0;
    for (int q = 0; q <= degree; q++)
      d = max(d, dot(v, a.diffs[k][q]));
    err[k] = max(err[k], d);
    err[k + 1] = d;
  }
  int64 fix = 2 * slack(v);
  for (int k = 0; k < K; k++)
    result[k] = dot(v, a.endpoints[k]) + err[k] + fix;
}
inline int64 face(const Table &tab, const C10 &w, const int64 *p0, const int64 *p1, const int64 *p2) {
  alignas(64) int64 a[VN];
  for (int i = 0; i < tab.nn; i++) {
    int64 r = p0[tab.vi[0][i]] + p1[tab.vi[1][i]] + p2[tab.vi[2][i]];
    for (int k = 0; k < 10; k++)
      r += int64(tab.basis[k][i]) * w[k];
    a[i] = r;
  }
  int64 hi = *max_element(a, a + tab.npos);
  for (auto c : tab.clip) {
    int64 u = (a[c.pos] + 1023) / 1024, v = (a[c.neg] + 1023) / 1024;
    hi = max(hi, (1024 - c.t) * u + c.t * v);
  }
  return hi;
}
// Return the certified lower bound scaled by D. Treat allocation or
// range failures as a failure to prove the graph exclusion.
inline int64 bound(const Table &T, const Graph &g, const Witness &w) {
  __int128 total = 0;
  for (auto &rows : w.y)
    for (auto &v : rows) {
      int64 n = 0;
      for (i32 x : v) {
        if (x < -2 * S || x > 2 * S)
          return 0;
        n += int64(x) * x;
      }
      if (n > 4LL * S * S)
        return 0;
      total -= n * (Q / (2 * S));
    }
  for (int x : w.lambda) {
    if (x < -2 * S || x > 2 * S)
      return 0;
    total += int64(x) * (T.pi - (x > 0 ? 2 : 0));
  }
  for (auto &row : w.price)
    for (int j = 0; j < 5; j++)
      if (row[j] < (j < 3 ? 0 : -2 * S) || row[j] > 2 * S)
        return 0;
  alignas(64) int64 p[E][2][K];
  for (int e = 0; e < E + NE; e++) {
    auto ij = e < E ? g.edge[e] : g.other[e - E];
    Nonedge v;
    v[L] = S;
    for (int l = 0; l < L; l++) {
      int64 a = 0;
      for (int r = 0; r < H; r++)
        a += int64(w.y[l][ij.i][r]) * w.y[l][ij.j][r];
      v[l] = (a + (a >= 0 ? S / 2 : -S / 2)) / S;
      total -= abs(a - int64(v[l]) * S) * (Q / S);
    }
    if (e >= E)
      total -= pairmax(T.pair[min(ij.d, 5) - 2], v);
    else
      for (int j = 0; j < 2; j++) {
        int s = j ? 1 : -1;
        Side z;
        copy(v.begin(), v.end(), z.begin());
        z[L + 1] = s * w.price[e][3];
        z[L + 2] = s * w.price[e][4];
        side(T, z, p[e][j]);
      }
  }
  for (const Face &f : g.face) {
    C10 z{};
    const int64 *values[3];
    for (int i = 0; i < 3; i++) {
      int e = f.e[i];
      const auto &m = w.price[e];
      values[i] = p[e][f.sign[i] > 0];
      z[1 + 3 * i] = m[0] + w.lambda[f.i[(i + 1) % 3]] + w.lambda[f.i[(i + 2) % 3]];
      z[2 + 3 * i] = m[1];
      z[3 + 3 * i] = m[2];
      z[0] = max(z[0], -z[1 + 3 * i]);
    }
    for (int i = 0; i < 3; i++)
      z[1 + 3 * i] += z[0];
    total -= face(T, z, values[0], values[1], values[2]);
  }
  return total < INT64_MIN || total > INT64_MAX ? 0 : int64(total);
}
inline bool passed(int64 q) { return __int128(q) * 10000000 > __int128(2438127603LL) * D; }
} // namespace rig
