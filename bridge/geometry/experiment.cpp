// Floating point discovery only. No optimizer output is a certificate.
#include "fit.h"
#include <iomanip>

static void samples(Fine& q, double sig, const string& path) {
    q.unpack(q.x);
    q.sides();
    ofstream out(path + ".sel"), other(path + ".non");
    out << setprecision(11);
    other << setprecision(11);
    for (int f = 0; f < F; f++) {
        const auto& s = q.sel[f];
        const auto& a = q.G.face[f];
        double u[Fine::CAP];
        q.values(f, u);
        q.softmax(u, s.n, sig);
        for (int i = 0; i < s.n; i++) if (u[i] > 1e-8) {
            out << f << " " << u[i];
            for (int j = 0; j < 3; j++) out << " " << a.i[j] << " " << Fine::H0 + Fine::DH * (s.k[j][i] + s.w[j][i]);
            out << "\n";
        }
    }
    for (int e = 0; e < NE; e++) {
        const auto& t = q.TN[e];
        const auto& a = q.G.other[e];
        double u[Fine::NW];
        for (int j = 0; j < Fine::NW; j++) {
            u[j] = t[L][j];
            for (int l = 0; l < L; l++) u[j] += q.coef[E + e][l] * t[l][j];
        }
        q.adjust(e, u);
        q.softmax(u, Fine::NW, sig);
        for (int j = 0; j < Fine::NW; j++) if (u[j] > 1e-8)
            other << e << " " << u[j] << " " << a.i << " " << a.j << " " << -1 / t[L][j] << "\n";
    }
    assert(out && other);
}

int main(int argc, char** argv) {
    if (argc != 11) return 2;
    string dir = string(argv[1]) + "/", input = dir + argv[2], output = dir + argv[3], word;
    ifstream(dir + "word") >> word;
    auto q = make_unique<Fine>();
    if (!q->build(word, dir + "refs")) return 3;
    Interval box[E];
    ifstream in(dir + argv[4]);
    for (auto& b : box) if (!(in >> b.a >> b.b)) return 4;
    q->region(box);
    ifstream virtuals(dir + string(argv[4]) + ".virtual");
    if (virtuals) q->virtual_box(virtuals);
    q->configure(input, atoi(argv[5]));
    Params p;
    if (!ifstream(input, ios::binary).read(reinterpret_cast<char*>(&p), sizeof p)) return 5;
    q->load(p);
    int rounds = atoi(argv[6]), steps = atoi(argv[7]);
    double first = atof(argv[8]), last = atof(argv[9]);
    q->prox = atof(argv[10]);
    Vec best = q->x;
    double best_score = -1e300;
    bool choose = getenv("GEOMETRY_BEST") && atoi(argv[5]) == 1;
    for (int i = 0; i < rounds; i++) {
        double score = q->rescore(15, true);
        if (i % 10 == 0) cout << argv[3] << " round " << i << " estimate " << score << endl;
        if (choose && score > best_score && i > rounds / 3) {
            double exact = q->rescore(0);
            q->parity ^= 1;
            if (exact > best_score) {
                best_score = exact;
                best = q->x;
            }
        }
        q->fit(first * pow(last / first, i / (rounds - 1.)), steps);
    }
    if (choose && q->rescore(0) < best_score) q->x = best;
    samples(*q, last, output);
    ofstream(output, ios::binary).write(reinterpret_cast<char*>(&q->par), sizeof p);
    ofstream(output + ".prices", ios::binary).write(reinterpret_cast<char*>(&q->prices[DX]), 8 * (D - DX));
    double score = q->rescore(0);
    cout << argv[3] << " estimated score " << setprecision(10) << score << " CPU seconds " << double(clock()) / CLOCKS_PER_SEC << endl;
}
