// Extra variables of Fine. For any one price, each term is either a function
// of one distance (Item) or of the three lengths of one triangle (face).
struct Item {
    int index;
    double values[NG], selected[NW];
};
vector<Item> items[E + NE];
double prices[D], price_gradient[D];
bool diagonals = false;
mutable int current_face;
mutable double terms[F][3][NZ][CAP];

struct Hinge {
    int opposite;                     // nonedge numbered from zero
    double center, chord;
    double midpoint[2][3], axis[3], shift[2];

    static double square(double z) { return z * z; }
    static double positive(double z) { return square(max(z, 0.)); }

    void read(istream& in) {
        in >> opposite >> center >> chord;
        for (auto& row : midpoint)
            for (double& z : row) in >> z;
        for (double& z : axis) in >> z;
        for (double& z : shift) in >> z;
        assert(in && 0 <= opposite && opposite < NE);
    }
    void other(double d, double* g) const {
        g[0] = -d;
        g[1] = d;
        for (int j = 0; j < 3; j++) {
            double c = chord + (j == 0 ? 0. : j == 1 ? .09 : -.09);
            g[2 + 2 * j] = -positive(d - c);
            g[3 + 2 * j] = -positive(c - d);
        }
    }
    // Side a is opposite to the far corner. With sign +1, side h
    // joins that corner to the lexicographically first end of a.
    void face(double a, double b, double h, double sign, double* g) const {
        double q = 1 - .5 * b * b, t = 1 - .5 * h * h;
        double u = (q + t) / sqrt(4 - a * a), v = sign * (t - q) / a;
        double n = sign * sqrt(max(0., 1 - u * u - v * v));
        double z = a - center;
        double du = u - midpoint[0][0] - z * midpoint[1][0];
        double dv = v - midpoint[0][1] - z * midpoint[1][1];
        double dn = n - midpoint[0][2] - z * midpoint[1][2];
        double upper = sqrt(square(du) + square(dv) + square(dn));
        double lower = sign * (u * axis[0] + v * axis[1] + n * axis[2]);
        g[0] = upper;
        g[1] = -lower;
        for (int j = 0; j < 3; j++) {
            double c = .5 * (chord + (j == 0 ? 0. : j == 1 ? .09 : -.09));
            g[2 + 2 * j] = 2 * positive(upper - c);
            g[3 + 2 * j] = 2 * positive(c + sign * (shift[0] + shift[1] * z) - lower);
        }
    }
};
Hinge hinge[E];

// The C++ search reads proposals. It does not check the inequality hypotheses.
void configure(const string& path, int mode) {
    diagonals = mode & 1;
    if (diagonals) {
        ifstream in(path + ".edges");
        for (int e = 0; e < E; e++) {
            Hinge& h = hinge[e];
            h.read(in);
            auto& data = items[E + h.opposite];
            size_t begin = data.size();
            data.resize(begin + NZ);
            for (int l = 0; l < NZ; l++) {
                int i = DX + e * NZ + l;
                scale[i] = l < 2 ? .04 : .15;
                data[begin + l].index = i;
            }
            for (int j = 0; j < NG; j++) {
                double g[NZ];
                h.other(-1 / PN[type[h.opposite]][L][j], g);
                for (int l = 0; l < NZ; l++) data[begin + l].values[j] = g[l];
            }
        }
    }
    if (mode & 2) {
        ifstream in(path + ".triangles");
        int count;
        in >> count;
        assert(in && count >= 0 && count <= NT);
        for (int i = DU; i < DU + count; i++) {
            int power;
            in >> power >> scale[i];
            for (int j = 0; j < 3; j++) {
                int e;
                double coef, sign, center;
                in >> e >> coef >> sign >> center;
                assert(in && 0 <= e && e < E + NE);
                Item& row = items[e].emplace_back();
                row.index = i;
                for (int k = 0; k < (e < E ? NF : NG); k++) {
                    double d = e < E ? r[k] : -1 / PN[type[e - E]][L][k];
                    double z = sign * (2 * asin(min(1., .5 * d))) - center;
                    double g = power ? max(z, 0.) : z;
                    row.values[k] = coef * (power == 2 ? g * g : g);
                }
            }
        }
    }
}

double contribution(int f, const double* y, int sample = -1) const {
    if (!diagonals) return 0;
    const auto& a = G.face[f];
    double v = 0;
    for (int j = 0; j < 3; j++) {
        int e = a.e[j];
        double g[NZ];
        hinge[e].face(y[j], y[(j + 1) % 3], y[(j + 2) % 3], -a.sign[j], g);
        for (int l = 0; l < NZ; l++) {
            v += prices[DX + NZ * e + l] * g[l];
            if (sample >= 0) terms[f][j][l][sample] = g[l];
        }
    }
    return v;
}

void adjust(int e, double* u) const {
    for (const auto& a : items[E + e])
        for (int j = 0; j < NW; j++) u[j] += prices[a.index] * a.selected[j];
}
