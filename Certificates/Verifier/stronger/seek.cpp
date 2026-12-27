// Optional search adapted from ../bulk/labels.cpp.
// Each proposed assignment must pass the independent integer check in filter.py.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <string>

using namespace std;
using Cost = int64_t;
constexpr int N = 25, F = 46, C = 3;

struct Table {
    Cost vertex[C], face[729], base, paircost[C][C];

    void read() {
        cin >> base;
        for (auto &price : vertex) cin >> price;
        for (int i = 0; i < C; i++) {
            for (int j = i; j < C; j++) {
                cin >> paircost[i][j];
                paircost[j][i] = paircost[i][j];
            }
        }
        // Each corner and the vertex across from it form one base-9 digit.
        for (int i = 0; i < 9; i++) {
            for (int j = i; j < 9; j++) {
                for (int k = j; k < 9; k++) {
                    int t[] = {i,j,k};
                    Cost price;
                    cin >> price;
                    do {
                        face[t[0] + 9 * (t[1] + 9 * t[2])] = price;
                    } while (next_permutation(t,t+3));
                }
            }
        }
        if (!cin) abort();
    }
};

struct Graph {
    int degree[N], adj[N][N], face[F][6], color[N], best_color[N];
    int nf[N], inc[N][F], delta[N][F], index[F];
    int order[N], counts[C];

    bool read(const string &word) {
        int i = 0, j = 0;
        for (char c : word) {
            if (i >= N) abort();
            if (c == ',') {
                degree[i++] = j;
                j = 0;
            } else if (c >= 'a' && c <= 'y' && j < N) {
                adj[i][j++] = c-'a';
            } else abort();
        }
        if (i != N-1) abort();
        degree[i] = j;
        int n = 0, across[N][N];
        for (auto &row : across) fill_n(row,N,-1);
        for (int a = 0; a < N; a++) {
            if (degree[a] > 8 || degree[a] < 4) return false;
            adj[a][degree[a]] = adj[a][0];
            for (int j = 0; j < degree[a]; j++) {
                int b = adj[a][j], c = adj[a][j+1];
                across[b][c] = a;
                if (a < b && a < c) {
                    if (n >= F) abort();
                    face[n][1] = a;
                    face[n][3] = b;
                    face[n++][5] = c;
                }
            }
        }
        if (n != F) abort();
        for (auto &row : face) {
            for (int k = 0; k < 6; k += 2) {
                int d = across[row[(k+5)%6]][row[(k+3)%6]];
                if (d < 0) abort();
                row[k] = d;
            }
        }
        // delta records the effect of a color change on each incident price index.
        fill_n(nf,N,0);
        for (int r = 0; r < F; r++) {
            int power = 1;
            for (int j = 0; j < 6; j++, power *= 3) {
                int i = face[r][j];
                if (nf[i] && inc[i][nf[i]-1] == r) delta[i][nf[i]-1] += power;
                else {
                    inc[i][nf[i]] = r;
                    delta[i][nf[i]++] = power;
                }
            }
        }
        for (int i = 0; i < N; i++) order[i] = i;
        return true;
    }

    Cost evaluate(const Table &T) {
        Cost sum = T.base;
        fill_n(counts,C,0);
        for (int i = 0; i < N; i++) {
            sum += T.vertex[color[i]];
            for (int j = 0; j < C; j++) sum += counts[j] * T.paircost[color[i]][j];
            counts[color[i]]++;
        }
        for (int r = 0; r < F; r++) {
            int z = 0;
            for (int j = 5; j >= 0; j--) z = 3*z + color[face[r][j]];
            index[r] = z;
            sum += T.face[z];
        }
        return sum;
    }

    Cost local(const Table &T, int i, int c) const {
        Cost t = T.vertex[c] - T.paircost[c][color[i]];
        for (int j = 0; j < C; j++) t += counts[j] * T.paircost[c][j];
        for (int j = 0; j < nf[i]; j++) {
            int z = index[inc[i][j]] + (c-color[i])*delta[i][j];
            t += T.face[z];
        }
        return t;
    }

    Cost improve(const Table &T, int init) {
        Cost current = evaluate(T);
        for (int r = 0; r < 12; r++) {
            bool changed = false;
            for (int k = 0; k < N; k++) {
                int i = order[(init + ((r&1)? N-1-k : k)) % N];
                int best = color[i];
                Cost value = local(T,i,best), original = value;
                for (int c = 0; c < C; c++) if (c != color[i]) {
                    Cost trial = local(T,i,c);
                    if (trial > value) {
                        value = trial;
                        best = c;
                    }
                }
                if (best == color[i]) continue;
                changed = true;
                for (int j = 0; j < nf[i]; j++)
                    index[inc[i][j]] += (best-color[i])*delta[i][j];
                counts[color[i]]--;
                counts[best]++;
                color[i] = best;
                current += value-original;
            }
            if (!changed) break;
        }
        return current;
    }

    Cost solve(const Table &T, int starts) {
        static constexpr int seed[5][5] = {
            {0,0,1,2,2}, {0,1,1,2,2}, {0,0,1,1,2}, {1,1,1,1,1}, {1,1,2,2,2}
        };
        Cost best = INT64_MIN;
        mt19937 gen(45897);
        for (int r = 0; r < starts; ++r) {
            if (r < 5) {
                for (int i = 0; i < N; ++i) color[i] = seed[r][degree[i]-4];
            } else {
                shuffle(order,order+N,gen);
                if (r % 4 == 1) {
                    for (int &c : color) c = gen() % C;
                } else {
                    copy_n(best_color,N,color);
                    int n = 2 + gen() % 8;
                    for (int i = 0; i < n; ++i) {
                        int &c = color[order[i]];
                        c = (c+1+gen()%2)%C;
                    }
                }
            }
            Cost t = improve(T, (r%25)*7);
            if (t > best) {
                best = t;
                copy_n(color,N,best_color);
                if (best >= 0) break;
            }
        }
        copy_n(best_color,N,color);
        if (best != evaluate(T)) abort();
        return best;
    }
};

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    int starts = atoi(argv[1]);
    if (starts < 1 || starts > 1000000) return 1;
    Table T;
    T.read();
    string word;
    while (cin >> word) {
        Graph g;
        if (g.read(word) && g.solve(T,starts) >= 0) {
            for (int c : g.color) cout << c;
            cout << '\n';
        } else cout << "-\n";
    }
}
