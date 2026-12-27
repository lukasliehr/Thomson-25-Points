// Extra variables and callbacks for the AVX-512 discovery engine.
// Included inside Fine. Implemented inequalities are documented in README.md.
struct DiagPair {
    int other;
    double a0, c, r[2][3], axis[3], shift[2];
    double knots[3], eta[NZ];
};
struct DiagState {
    int count = 0;
    DiagPair edge[E]{};
};
struct alignas(64) DiagTable {
    double eta[NZ];
    DiagPair initial;
    double axisScale;
    float raw[NZ][NG], few[NZ][32], use[NZ][64];
    F16 grad;
};
DiagState diagState;
unique_ptr<DiagTable[]> diagData;
int diagCount[NE]{}, diagOther[NE][3]{};
bool diagActive = false;
double diagScale = 1.;
double diagDynamics = getenv("DIAG_DYN") ? atof(getenv("DIAG_DYN")) : 0.;
bool diagMoving = false;
struct alignas(64) DiagDeriv {
    float v[3][16];
};
unique_ptr<DiagDeriv[]> diagJac;
static double dpos(double v) { return max(0., v); }
static F16 dpos(F16 v) { return _mm512_max_ps(v, all(0)); }
static double dsqrt(double v) { return sqrt(max(0., v)); }
static F16 dsqrt(F16 v) { return _mm512_sqrt_ps(dpos(v)); }
static double dval(double, double v) { return v; }
static F16 dval(F16, double v) { return all(float(v)); }

template<class T>
static inline void diagPoint(T a, T b, T h, int sign, T* p) {
    auto k = [a](double x) { return dval(a, x); };
    T q = k(1) - k(.5) * b * b, t = k(1) - k(.5) * h * h;
    p[0] = (q + t) / dsqrt(k(4) - a * a);
    p[1] = k(sign) * (t - q) / a;
    p[2] = k(sign) * dsqrt(k(1) - p[0] * p[0] - p[1] * p[1]);
}

// Face terms. The two constant shifts of the linear terms cancel with
// the opposite diagonal. This centers the single-precision evaluations.
template<class T>
inline void diagTerms(int e, int sign, T a, T b, T h, T* v) const {
    auto k = [a](double x) { return dval(a, x); };
    auto square = [](T z) { return z * z; };
    const DiagPair& H = diagState.edge[e];
    T p[3];
    diagPoint(a, b, h, sign, p);
    const T z = a - k(H.a0);
    T s = k(0), w = k(0);
    for (int j = 0; j < 3; j++) {
        const T dx = p[j] - k(H.r[0][j]) - z * k(H.r[1][j]);
        s += dx * dx;
        w += k(H.axis[j]) * p[j];
    }
    const T upper = dsqrt(s) - k(.5 * H.c);
    const T lower = k(.5 * H.c) + k(sign) * (k(H.shift[0]) + k(H.shift[1]) * z - w);
    v[0] = upper;
    v[1] = lower;
    for (int j = 0; j < 3; j++) {
        const T offset = k(.5 * H.knots[j]);
        v[2 + 2 * j] = k(2) * square(dpos(upper - offset));
        v[3 + 2 * j] = k(2) * square(dpos(lower + offset));
    }
    if (diagState.count > 8) {
        const int i = sign > 0;
        v[8 + i] = -square(dpos(-upper));
        v[9 - i] = v[2];
        v[10 + i] = -square(dpos(-lower));
        v[11 - i] = v[3];
        v[12] = dpos(upper);
        v[13] = dpos(lower);
        v[14] = k(2) * s - k(.5 * H.c * H.c);
        T t = k(0);
        for (int j = 0; j < 3; j++)
            t += square(p[j] - k(.5 * sign * H.c * H.axis[j]));
        v[15] = k(2) * t - k(2 - .5 * H.c * H.c);
    }
}
static void diagOpposite(const DiagPair& H, double d, double* v) {
    auto square = [](double z) { return z * z; };
    const double x = d - H.c;
    v[0] = -x;
    v[1] = x;
    for (int j = 0; j < 3; j++) {
        v[2 + 2 * j] = -square(dpos(x - H.knots[j]));
        v[3 + 2 * j] = -square(dpos(H.knots[j] - x));
    }
    v[8] = v[9] = -2 * v[3];
    v[10] = v[11] = -2 * v[2];
    v[12] = -dpos(x);
    v[13] = -dpos(-x);
    v[14] = H.c * H.c - d * d;
    v[15] = -v[14];
}
void diagSample(int f, Sample& s) const {
    if (!diagActive) return;
    const auto& a = G.face[f];
    for (int j = 0; j < 3; j++) {
        double g[NZ]{};
        diagTerms(a.e[j], -a.sign[j], s.y[j], s.y[(j + 1) % 3], s.y[(j + 2) % 3], g);
        if (diagMoving) diagPoint(s.y[j], s.y[(j + 1) % 3], s.y[(j + 2) % 3], -a.sign[j], g+8);
        for (int k = 0; k < NZ; k++) s.diag[j][k] = g[k];
    }
}
double diagExact(int f, const double* y) const {
    if (!diagActive) return 0.;
    const auto& a = G.face[f];
    double val = 0.;
    for (int j = 0; j < 3; j++) {
        int e = a.e[j];
        double g[NZ];
        diagTerms(e, -a.sign[j], y[j], y[(j + 1) % 3], y[(j + 2) % 3], g);
        for (int k = 0; k < diagState.count; k++) val += diagData[e].eta[k] * g[k];
    }
    return val;
}
#ifdef DIAG_FAST
// All three normal heights share the same tetrahedral volume.
// The scan and refinement are only searches for candidate maxima.
// The final score calls diagExact independently at those candidates.
static inline F16 diagRoot(F16 x) {
    x = _mm512_max_ps(x, all(1.e-16f));
    F16 t = _mm512_rsqrt14_ps(x);
    F16 u = x * t;
    return u * (all(1.5f) - all(.5f) * u * t);
}
inline F16 diagFastVector(int f, const F16* y) const {
    auto& a = G.face[f];
    F16 p[] = {y[0]*y[0], y[1]*y[1], y[2]*y[2]};
    const F16 t = p[1] + p[2] - p[0];
    const F16 area = diagRoot(p[1] * p[2] * (all(4) - p[0]) - t * t);
    F16 val = all(0);
    for (int j = 0; j < 3; j++) {
        int e = a.e[j], sign = -a.sign[j];
        const auto& H = diagState.edge[e];
        const auto* w = diagData[e].eta;
        const F16 b = p[(j+1)%3], h = p[(j+2)%3], r = all(4)-p[j];
        F16 ia = _mm512_rcp14_ps(y[j]), ir = _mm512_rsqrt14_ps(r);
        ia *= all(2) - y[j]*ia;
        ir *= all(1.5f) - all(.5f)*r*ir*ir;
        const F16 u = (all(2)-all(.5f)*(b+h))*ir;
        const F16 v = all(.5f*sign)*(b-h)*ia, n = all(sign)*area*ia*ir;
        const F16 z = y[j] - all(H.a0);
        const F16 du = u - all(H.r[0][0]) - z*all(H.r[1][0]);
        const F16 dv = v - all(H.r[0][1]) - z*all(H.r[1][1]);
        const F16 dn = n - all(H.r[0][2]) - z*all(H.r[1][2]);
        const F16 x = diagRoot(du*du + dv*dv + dn*dn) - all(.5*H.c);
        const F16 l = all(.5*H.c + sign*H.shift[0]) + all(sign*H.shift[1])*z -
                      all(sign*H.axis[0])*u - all(sign*H.axis[1])*v - all(sign*H.axis[2])*n;
        val += all(w[0])*x + all(w[1])*l;
        for (int k = 0; k < 3; k++) {
            const F16 offset = all(.5*H.knots[k]);
            F16 a = dpos(x-offset), b = dpos(l+offset);
            val += all(2*w[2+2*k])*a*a + all(2*w[3+2*k])*b*b;
        }
    }
    return val;
}
#endif
inline F16 diagVector(int f, const F16* y) const {
    F16 value = all(0);
    if (!diagActive) return value;
#ifdef DIAG_FAST
    if (diagState.count == 8) return diagFastVector(f, y);
#endif
    const auto& a = G.face[f];
    for (int j = 0; j < 3; j++) {
        int e = a.e[j];
        F16 g[NZ];
        diagTerms(e, -a.sign[j], y[j], y[(j + 1) % 3], y[(j + 2) % 3], g);
        for (int k = 0; k < 8; k++) value += all(diagData[e].eta[k]) * g[k];
        if (diagState.count > 8)
            for (int k = 8; k < NZ; k++) value += all(diagData[e].eta[k]) * g[k];
    }
    return value;
}

void diagLoad() {
    for (int i = DX; i < DX + E * NZ; i++) {
        scale[i] = 1.;
        x[i] = 0.;
    }
    if (!diagActive) return;
    for (int e = 0; e < E; e++) {
        diagData[e].initial = diagState.edge[e];
        for (int k = 0; k < NZ; k++) {
            int i = DX + e * NZ + k;
            x[i] = diagState.edge[e].eta[k];
            scale[i] = diagScale * (k < 2 || k >= 12 ? .04 : .15);
            if (diagMoving && k >= 8) {
                scale[i] = diagDynamics * (k == 11 || k == 15 ? 1.5 : .16);
                x[i] = 4.;
            }
        }
    }
}
void diagUnpack(const Vec& v) {
    if (!diagActive) return;
    for (int e = 0; e < E; e++) {
        auto& table = diagData[e];
        table.grad = all(0);
        for (int k = 0; k < NZ; k++) {
            int i = DX + e * NZ + k;
            table.eta[k] = k >= diagState.count ? 0. : max(0., scale[i] * v[i]);
        }
        if (diagMoving) {
            auto& h = diagState.edge[e];
            const auto& base = table.initial;
            auto delta = [&](int k) { int i = DX + e * NZ + k; return scale[i] * v[i] - 4.; };
            for (int i = 0; i < 3; i++) h.r[0][i] = base.r[0][i] + delta(8+i);
            h.r[1][0] = base.r[1][0] + delta(11);
            double norm = 0;
            for (int i = 0; i < 3; i++) {
                h.axis[i] = base.axis[i] + (i < 2 ? delta(12+i) : 0.);
                norm += h.axis[i] * h.axis[i];
            }
            table.axisScale = 1. / sqrt(norm);
            for (auto& x : h.axis) x *= table.axisScale;
            for (int i = 0; i < 2; i++) h.shift[i] = base.shift[i] + delta(14+i);
        }
    }
}
void diagStore() {
    if (diagActive)
        for (int e = 0; e < E; e++)
            copy_n(diagData[e].eta, NZ, diagState.edge[e].eta);
}
double diagMovingFace(int f, const Sample& s) const {
    const int i = int(&s - sel[f].data());
    double value = 0.;
    for (int j = 0; j < 3; j++) {
        const auto& face = G.face[f];
        const int e = face.e[j], sign = -face.sign[j];
        const auto& h = diagState.edge[e];
        const auto& t = diagData[e];
        float* v = diagJac[f * CAP + i].v[j];
        const float* p = s.diag[j] + 8;
        const double z = s.y[j] - h.a0;
        double d[3], r = 0., proj = 0.;
        for (int k = 0; k < 3; k++) {
            d[k] = p[k] - h.r[0][k] - z * h.r[1][k];
            r += d[k] * d[k];
            proj += p[k] * h.axis[k];
        }
        r = sqrt(r);
        double upper = r - .5 * h.c, lower = .5 * h.c + sign * (h.shift[0] + h.shift[1]*z - proj);
        v[0] = upper; v[1] = lower;
        double gu = t.eta[0], gl = t.eta[1];
        value += upper * gu + lower * gl;
        for (int k = 0; k < 3; k++) {
            double b = dpos(upper - .5 * h.knots[k]), a = dpos(lower + .5 * h.knots[k]);
            int l = 2 + 2 * k;
            v[l] = 2*b*b;
            v[l+1] = 2*a*a;
            gu += 4*b*t.eta[l];
            gl += 4*a*t.eta[l+1];
            value += 2*(b*b*t.eta[l] + a*a*t.eta[l+1]);
        }
        for (int k = 0; k < 3; k++) v[8+k] = -gu * d[k] / max(1e-10, r);
        v[11] = z * v[8];
        for (int k = 0; k < 2; k++) v[12+k] = -sign * gl * (p[k] - proj * h.axis[k]) * t.axisScale;
        v[14] = sign * gl; v[15] = v[14] * z;
    }
    return value;
}
double diagFace(int f, const Sample& s) const {
    if (!diagActive) return 0.;
    if (diagMoving) return diagMovingFace(f,s);
    F8 h = _mm512_setzero_pd();
    for (int j = 0; j < 3; j++) {
        const auto& a = diagData[G.face[f].e[j]];
        h += wide(s.diag[j]) * _mm512_load_pd(a.eta);
        if (diagState.count > 8) h += wide(s.diag[j] + 8) * _mm512_load_pd(a.eta + 8);
    }
    return _mm512_reduce_add_pd(h);
}
void diagFaceGrad(int f, const Sample& s, double w) {
    if (!diagActive) return;
    int i = diagMoving ? int(&s - sel[f].data()) : 0;
    for (int j = 0; j < 3; j++) {
        const float* data = diagMoving ? diagJac[f * CAP + i].v[j] : s.diag[j];
        diagData[G.face[f].e[j]].grad += all(w) * _mm512_loadu_ps(data);
    }
}
F16 diagGrid(int e, int j) const {
    F16 s = all(0);
    for (int i = 0; i < diagCount[e]; i++) {
        const auto& a = diagData[diagOther[e][i]];
        for (int k = 0; k < diagState.count; k++)
            s += all(a.eta[k]) * _mm512_load_ps(a.raw[k] + j);
    }
    return s;
}
double diagNon(int e, int j) const {
    double s = 0;
    for (int i = 0; i < diagCount[e]; i++) {
        const auto& a = diagData[diagOther[e][i]];
        for (int k = 0; k < diagState.count; k++) s += a.eta[k] * a.raw[k][j];
    }
    return s;
}
void diagCentre(int e) {
    for (int i = 0; i < diagCount[e]; i++) {
        auto& a = diagData[diagOther[e][i]];
        for (int k = 0; k < diagState.count; k++) {
            copy_n(a.few[k], 32, a.use[k]);
            for (int h = 0; h < 2; h++) copy_n(a.raw[k] + window[e][h], 16, a.use[k] + 32 + 16 * h);
        }
    }
}
void diagNonEval(int e, F16* u) const {
    for (int i = 0; i < diagCount[e]; i++) {
        const auto& a = diagData[diagOther[e][i]];
        for (int k = 0; k < diagState.count; k++)
            for (int j = 0; j < 4; j++) u[j] += all(a.eta[k]) * _mm512_load_ps(a.use[k] + 16 * j);
    }
}
void diagNonGrad(int e, const F16* w) {
    for (int i = 0; i < diagCount[e]; i++) {
        auto& a = diagData[diagOther[e][i]];
        alignas(64) float g[NZ]{};
        for (int k = 0; k < diagState.count; k++) {
            F16 s = all(0);
            for (int j = 0; j < 4; j++) s += w[j] * _mm512_load_ps(a.use[k] + 16 * j);
            g[k] = _mm512_reduce_add_ps(s);
        }
        a.grad += _mm512_load_ps(g);
    }
}
void diagFinish(const Vec& v, Vec& g) {
    for (int e = 0; e < E; e++) {
        alignas(64) float t[NZ]{};
        if (diagActive) _mm512_store_ps(t, diagData[e].grad);
        for (int k = 0; k < NZ; k++) {
            int i = DX + e * NZ + k;
            g[i] = (k >= diagState.count && !diagMoving) || (v[i] <= 0 && t[k] > 0) ? 0. : scale[i] * t[k];
        }
    }
}

// Install one family of directions. Existing face samples are retained.
void diagAttach(const DiagState& st) {
    diagState = st;
    diagActive = st.count > 0;
    diagMoving = st.count == 8 && diagDynamics > 0;
    if (diagMoving && !diagJac) diagJac = make_unique<DiagDeriv[]>(F * CAP);
    fill_n(diagCount, NE, 0);
    if (diagActive) {
        if (!diagData) diagData = make_unique<DiagTable[]>(E);
        for (int e = 0; e < E; e++) {
            auto& H = diagState.edge[e];
            auto& a = diagData[e];
            int i = H.other;
            assert(i >= 0 && i < NE && diagCount[i] < 3);
            diagOther[i][diagCount[i]++] = e;
            const auto& t = dist[type[i]];
            for (int j = 0; j < NG + 32; j++) {
                double d = -1. / (j < NG ? t.all[L][j] : t.few[L][j - NG]), g[NZ];
                diagOpposite(H, d, g);
                for (int k = 0; k < NZ; k++) (j < NG ? a.raw[k][j] : a.few[k][j - NG]) = g[k];
            }
        }
        for (int f = 0; f < F; f++)
            for (auto& s : sel[f]) diagSample(f, s);
    }
    diagLoad();
    for (int i = DX; i < DX + E * NZ; i++) x[i] /= scale[i];
    diagUnpack(x);
}

void diagInit(int count = 8, double sig = 2.e-6, double ridge = .001, double offset = .09) {
    if (!count) { diagAttach({}); return; }
    assert(count >= 2 && count <= NZ);
    unpack(x);
    struct Stats {
        int i;
        double a, b, p[3], q[3];
        void add(double w, double r, double* x) {
            a += w * r;
            b += w * r * r;
            for (int k = 0; k < 3; k++) p[k] += w * x[k], q[k] += w * r * x[k];
        }
    };
    Stats stats[E][2]{};
    for (int f = 0; f < F; f++) {
        assert(!sel[f].empty());
        const auto& face = G.face[f];
        vector<double> prob;
        for (const auto& s : sel[f]) prob.push_back(exact(f, s.y));
        double m = *max_element(prob.begin(), prob.end()), z = 0.;
        for (double& p : prob) z += p = exp(max(-700., (p - m) / sig));
        for (size_t j = 0; j < sel[f].size(); j++) {
            double* y = sel[f][j].y;
            for (int i = 0; i < 3; i++) {
                double p[3];
                int sign = -face.sign[i];
                auto& s = stats[face.e[i]][sign < 0];
                diagPoint(y[i], y[(i+1)%3], y[(i+2)%3], sign, p);
                s.add(prob[j] / z, y[i], p);
                s.i = face.i[i];
            }
        }
    }
    DiagState proposal{};
    proposal.count = count;
    for (int e = 0; e < E; e++) {
        auto& h = proposal.edge[e];
        auto& l = stats[e][0];
        auto& r = stats[e][1];
        h.other = -1;
        for (int i = 0; i < NE; i++)
            if (G.other[i].i == min(l.i,r.i) && G.other[i].j == max(l.i,r.i)) h.other = i;
        h.a0 = .5 * (l.a + r.a);
        h.knots[1] = offset;
        h.knots[2] = -offset;
        for (int k = 0; k < 3; k++) {
            auto slope = [&](const Stats& t) { return (t.q[k] - t.a * t.p[k]) / (ridge + max(0., t.b - t.a * t.a)); };
            double a = slope(l), b = slope(r);
            double u = l.p[k] + a * (h.a0 - l.a), v = r.p[k] + b * (h.a0 - r.a);
            h.axis[k] = u - v;
            h.r[0][k] = (u + v) * .5;
            h.r[1][k] = (a + b) * .5;
            h.c += (u - v) * (u - v);
        }
        h.c = sqrt(h.c);
        for (int k = 0; k < 3; k++) {
            h.axis[k] /= h.c;
            for (int i = 0; i < 2; i++) h.shift[i] += h.r[i][k] * h.axis[k];
        }
    }
    diagAttach(proposal);
}
