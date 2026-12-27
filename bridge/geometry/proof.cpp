// Directed arithmetic for one box, using the existing triangle and spline proof.
#include "../../cells/enclose.h"
#include <iostream>

namespace cert {
struct Hinge {
    I center, chord, r[2][3], c[3], shift[2], price[8];

    // Price at the nonedge and its derivative in the local interval coordinate.
    void other(I& value, I& der, const Segment& s) const {
        I a = price[1] - price[0];
        value = value + a * s.m;
        der = der + s.h * a;
        for (int j = 0; j < 3; j++) {
            I threshold = chord + rat(j == 0 ? 0 : j == 1 ? 9 : -9, 100);
            I p = price[2 + 2 * j], q = price[3 + 2 * j];
            value = value - p * sq(pos(s.m - threshold)) - q * sq(pos(threshold - s.m));
            der = der + 2 * s.h * (q * pos(threshold - s.d) - p * pos(s.d - threshold));
        }
    }

    // x[0] is the common side. Evaluate the face summand or enclose
    // all three derivatives on the box. If needed, request a smaller box.
    bool face(const I* x, int sign, I& value, I* gradient, I* linear = nullptr) const {
        I a = x[0], b = x[1], h = x[2];
        I q = 1 - sq(b) / 2, t = 1 - sq(h) / 2, root = (4 - sq(a)).sqrt();
        I u = (q + t) / root, v = sign * (t - q) / a;
        I nsq = 1 - sq(u) - sq(v);
        if (nsq.a < U / 4096) return false;
        I n = sign * nsq.sqrt();
        I z = a - center;
        I du = u - r[0][0] - z * r[1][0];
        I dv = v - r[0][1] - z * r[1][1];
        I dn = n - r[0][2] - z * r[1][2];
        I dist = (sq(du) + sq(dv) + sq(dn)).sqrt();
        if (dist.a < U / 4096) return false;
        I axis = sign * (u * c[0] + v * c[1] + n * c[2]);
        I offset = sign * (shift[0] + shift[1] * z);
        I gd = price[0], gp = price[1], go;
        if (!gradient) {
            I term = gd * dist - gp * axis;
            value = value + term;
            *linear = *linear + term;
        }
        for (int j = 0; j < 3; j++) {
            I m = (chord + rat(j == 0 ? 0 : j == 1 ? 9 : -9, 100)) / 2;
            I p = price[2 + 2 * j], q = price[3 + 2 * j];
            I y = pos(dist - m), w = pos(m + offset - axis);
            if (!gradient) value = value + 2 * (p * sq(y) + q * sq(w));
            else {
                gd = gd + 4 * p * y;
                go = go + 4 * q * w;
            }
        }
        if (!gradient) return true;
        gp = gp + go;
        I norm = gd / dist;
        I gu = norm * du - sign * c[0] * gp, gv = norm * dv - sign * c[1] * gp;
        I gn = (norm * dn - sign * c[2] * gp) / (sign * n) * I(sign);
        // dn_raw = -(u du_raw + v dv_raw) / n, for either sign of n.
        gu = gu - gn * u;
        gv = gv - gn * v;
        I gr = sign * shift[1] * go - norm * (du * r[1][0] + dv * r[1][1] + dn * r[1][2]);
        gradient[0] = gr + gu * u * a / (4 - sq(a)) - gv * v / a;
        gradient[1] = b * (sign * gv / a - gu / root);
        gradient[2] = h * (-sign * gv / a - gu / root);
        return true;
    }
};
static I projection[300];
static Hinge hinge[69];
static vector<int> opposite[300];
static Z samples[300], linear_samples[300];
static int next_index;
struct Priced : Poly {
    int index = next_index++;
    pair<I,I> eval(const Basis& x, const Segment& s) const {
        auto [v, d] = Poly::eval(x, s);
        v = v + projection[index] * x.p[1][0];
        d = d - s.h * s.d * projection[index];
        samples[index] = max(samples[index], v.a);
        I linear = v;
        for (int e : opposite[index]) {
            const auto& h = hinge[e];
            linear = linear + s.m * (h.price[1] - h.price[0]);
            h.other(v, d, s);
        }
        linear_samples[index] = max(linear_samples[index], linear.a);
        return {v,d};
    }
};
}

#define Poly Priced
#include "../../consistency/proof.h"
#undef Poly

namespace cert {
static I input() {
    Z v;
    check(bool(cin >> v) && -8 * U <= v && v <= 8 * U);
    return point(v);
}

struct BoxProof {
    Proof orig;
    curve::Cells rows[3];
    Z cells = 0, ablation = 0, linear_score = 0;
    Z face(const Face& f, Z eps) {
        Z best = -1000 * U;
        Z sample = -1000 * U, linear_sample = -1000 * U;
        auto visit = [&](auto& visit, array<unsigned,3> code) -> void {
            ++cells;
            array<const Side*,3> x;
            for (int j = 0; j < 3; j++) {
                check(code[j] > 0 && code[j] < (1u << 18));
                x[j] = rows[j].get(code[j]);
            }
            Geometry z(x);
            if (z.discarded) return;
            Z w[3];
            I value, gradient[3], linear;
            bool split = z.split;
            for (int i = 0; i < 3 && !split; i++) {
                int j = (i + 1) % 3, k = (i + 2) % 3;
                I m[3] = {x[i]->m, x[j]->m, x[k]->m};
                I d[3] = {x[i]->d, x[j]->d, x[k]->d};
                I g[3];
                const auto& h = hinge[f.e[i]];
                split = !h.face(m, -f.sign[i], value, nullptr, &linear) || !h.face(d, -f.sign[i], value, g);
                if (!split)
                    for (int l = 0; l < 3; l++) gradient[(i + l) % 3] = gradient[(i + l) % 3] + g[l];
            }
            if (!split) {
                Z extra = 0;
                I original;
                for (int i = 0; i < 3; i++) {
                    int j = (i + 1) % 3, k = (i + 2) % 3;
                    original = original + x[i]->q + x[i]->mu * z.angle[i];
                    I y = x[i]->imu * z.g[i][0] + (x[j]->imu - x[i]->imu) * z.g[i][1]
                        + (x[k]->imu - x[i]->imu) * z.g[i][2];
                    I g = x[i]->dq + x[i]->h * (x[i]->dmu * z.ga[i][i] + y + gradient[i]);
                    w[i] = g.mag();
                    extra = guard(Wide(extra) + w[i]);
                }
                if (z.seed) {
                    sample = max(sample, original.a);
                    linear_sample = max(linear_sample, (original + linear).a);
                }
                value = value + original;
                best = max(best, value.b);
                if (value.b + extra <= best + eps) return;
                if (*max_element(code.begin(),code.end()) >= (1u << 17)) {
                    best = max(best, guard(Wide(value.b) + extra));
                    return;
                }
            } else {
                for (int i = 0; i < 3; i++) w[i] = x[i]->h.mag();
            }
            int i = int(max_element(w,w+3) - w);
            code[i] *= 2;
            visit(visit, code);
            code[i]++;
            visit(visit, code);
        };
        visit(visit, {1,1,1});
        check(sample > -1000 * U);
        ablation = guard(Wide(ablation) - sample);
        check(linear_sample > -1000 * U);
        linear_score = guard(Wide(linear_score) - linear_sample);
        return guard(Wide(best) + eps);
    }

    Z bound(const Graph& graph, const curve::InputData<24>& w, const Range* box, I constant, Z eps) {
        I total = -constant, lambda[25];
        Priced p[300];
        for (int i = 0; i < 25; i++) {
            lambda[i] = curve::read(w.lambda[i]);
            total = total + twopi() * lambda[i];
            for (const auto& y : w.y)
                for (int t : y[i]) total = total - sq(curve::read(t)) / 2;
        }
        ablation = linear_score = total.b;
        fill_n(samples, 300, -1000 * U);
        fill_n(linear_samples, 300, -1000 * U);
        for (int e = 0; e < 300; e++) {
            auto [i,j,d] = e < 69 ? graph.edge[e] : graph.other[e-69];
            for (int l = 0; l < 13; l++) {
                Wide z = 0;
                for (int r = 0; r < 24; r++) z += Wide(w.y[l][i][r]) * w.y[l][j][r];
                constexpr int denom = 1 << (2 * curve::scale - B);
                p[e].h[l] = I(div_lo(z, denom), -div_lo(-z, denom));
            }
            if (e >= 69) {
                total = total - point(orig.nonedge(orig.pool(box[e]), p[e], eps / 150));
                check(samples[e] > -1000 * U);
                ablation = guard(Wide(ablation) - samples[e]);
                check(linear_samples[e] > -1000 * U);
                linear_score = guard(Wide(linear_score) - linear_samples[e]);
            }
        }
        for (const auto& f : graph.face) {
            curve::Rates m[3];
            for (int i = 0; i < 3; i++) {
                int e = f.e[i];
                m[i].setup(w.edge[e], lambda[f.i[(i+1)%3]] + lambda[f.i[(i+2)%3]], f.sign[i]);
                rows[i].start(orig.pool(box[e]), p[e], m[i]);
            }
            total = total - point(face(f, eps));
        }
        return total.a;
    }
};

void run() {
    string word;
    int tolerance;
    Graph graph;
    check(bool(cin >> word >> tolerance) && graph.parse(word) && tolerance >= 1 && tolerance <= 100);
    Range box[300];
    int pair_index[N][N] = {};
    constexpr int limits[] = {0, 0, 925, 1200, 1500, 1750};
    for (int e = 0; e < 300; e++) {
        if (e < 69) {
            int l,h;
            check(bool(cin >> l >> h) && 580 <= l && l < h && h <= 1175);
            box[e] = {l,h};
        } else {
            auto [i,j,d] = graph.other[e-69];
            box[e] = {limits[min(5,d)],2000};
            pair_index[i][j] = pair_index[j][i] = e;
        }
    }
    int relax;
    check(bool(cin >> relax) && (relax == 0 || relax == 1));
    if (relax) {
        for (int e = 69; e < 300; e++) {
            int l;
            check(bool(cin >> l) && 580 <= l && l < 2000);
            box[e] = {l,2000};
        }
    }
    for (int e = 0; e < 69; e++) {
        vector<int> corners;
        for (const auto& f : graph.face)
            for (int j = 0; j < 3; j++) if (f.e[j] == e) corners.push_back(f.i[j]);
        check(corners.size() == 2);
        int k = pair_index[corners[0]][corners[1]];
        check(k >= 69);
        opposite[k].push_back(e);
        Hinge& h = hinge[e];
        h.center = input();
        h.chord = input();
        for (auto& row : h.r)
            for (auto& v : row) v = input();
        I norm;
        for (auto& v : h.c) { v = input(); norm = norm + sq(v); }
        check(norm.b <= U);
        for (auto& v : h.shift) v = input();
        for (auto& v : h.price) { v = input(); check(v.a >= 0); }
    }
    I constant = input() + I(-4, 0);
    for (I& coefficient : projection) {
        I m = input();
        coefficient = m + I(-1,1);
    }
    curve::InputData<24> w;
    for (auto& y : w.y)
        for (auto& row : y)
            for (auto& z : row) check(bool(cin >> z));
    for (auto& z : w.lambda) check(bool(cin >> z));
    for (auto& row : w.edge)
        for (auto& z : row) check(bool(cin >> z));
    string extra;
    check(!(cin >> extra) && cin.eof());
    BoxProof proof;
    Z low = proof.bound(graph, w, box, constant, U * tolerance / 1000000);
    check(next_index == 300);
    cout << low << " " << proof.cells << " " << proof.orig.univ << " " << proof.ablation
         << " " << proof.linear_score << endl;
}
}
int main() { cert::run(); }
