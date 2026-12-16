#pragma once
#include <algorithm>
#include <array>
#include <sstream>
#include <vector>
#include <string>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <ctime>
#include <cassert>
#include <iostream>
using namespace std;
constexpr int N = 25, F = 46, E = 69, NE = 231;
#ifdef WIDE
constexpr int L = 13;
#else
constexpr int L = 7;
#endif
constexpr double U = 243.8127603;
struct Face {
  int i[3], e[3], sign[3];
};
struct Pair {
  int i, j, d;
};
struct Graph {
  string word;
  Face face[F];
  Pair edge[E], other[NE];
  int degree[N];
  bool parse(string w) {
    word = w;
    vector<int> nb[N];
    int v = 0;
    for (char c : w) {
      if (c == ',') {
        if (++v >= N)
          return false;
      } else {
        int u = c - 'a';
        if (u < 0 || u >= N || u == v)
          return false;
        nb[v].push_back(u);
      }
    }
    if (v != N - 1)
      return false;
    int adj[N][N] = {}, dist[N][N];
    for (int i = 0; i < N; i++) {
      degree[i] = nb[i].size();
      if (degree[i] < 3)
        return false;
      for (int j : nb[i])
        if (adj[i][j]++)
          return false;
      for (int j = 0; j < N; j++)
        dist[i][j] = i == j ? 0 : adj[i][j] ? 1 : N;
    }
    for (int k = 0; k < N; k++)
      for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++)
          dist[i][j] = min(dist[i][j], dist[i][k] + dist[k][j]);
    int e = 0, t = 0, f = 0;
    for (int i = 0; i < N; i++)
      for (int j = i + 1; j < N; j++) {
        if (dist[i][j] >= N || adj[i][j] != adj[j][i])
          return false;
        if (adj[i][j]) {
          if (e >= E)
            return false;
          edge[e] = {i, j, 1};
          adj[i][j] = adj[j][i] = ++e;
        } else {
          if (t >= NE)
            return false;
          other[t++] = {i, j, dist[i][j]};
        }
      }
    int used[E][2] = {};
    for (int i = 0; i < N; i++)
      for (int p = 0; p < degree[i]; p++) {
        int j = nb[i][p], k = nb[i][(p + 1) % degree[i]];
        int q = find(nb[j].begin(), nb[j].end(), i) - nb[j].begin();
        if (q == degree[j] || nb[j][(q + degree[j] - 1) % degree[j]] != k)
          return false;
        if (i < min(j, k)) {
          if (f >= F)
            return false;
          Face &a = face[f++];
          a.i[0] = i;
          a.i[1] = j;
          a.i[2] = k;
          for (int r = 0; r < 3; r++) {
            int x = a.i[(r + 1) % 3], y = a.i[(r + 2) % 3];
            a.e[r] = adj[x][y] - 1;
            a.sign[r] = x > y ? 1 : -1;
            if (a.e[r] < 0 || used[a.e[r]][x > y]++)
              return false;
          }
        }
      }
    return e == E && f == F && t == NE;
  }
};
