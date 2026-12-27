// Simultaneous directed enclosure for the two optional price layers.
// Reuse the exact signed angle, Legendre polynomial, spline and diagonal code.
#define main unused_diagonal_main
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#include "../geometry/proof.cpp"
#undef main
#pragma GCC diagnostic pop

namespace cert {
struct Affine {
    Z offset{};
    Z angle[3]{}, side[3]{}, bend[3]{};
    bool negative{};
};
struct Joint {
    Proof orig;
    curve::Cells rows[3];
    Z charge{}, knot[E]{};
    std::vector<Affine> lines[F];
    bool diagonal[E]{};

    static Z scalar(Z lo, Z hi) {
        Z x;
        check(bool(std::cin >> x) && lo <= x && x <= hi);
        return x;
    }
    void readLines(const Graph& graph) {
        int n = int(scalar(0, 192));
        for (auto& k : knot) k = scalar(0, 2 * U);
        for (int l = 0; l < n; l++) {
            int target = int(scalar(0, F - 1));
            Z a[N], b[E], d[E];
            I cost;
            for (Z& u : a) { u = scalar(-U, U); cost = cost + twopi() * point(u); }
            for (Z& u : b) u = scalar(-U, U);
            for (Z& u : d) u = scalar(-U, U);
            for (int h = 0; h < F; h++) {
                const auto& f = graph.face[h];
                Affine z;
                z.negative = h == target;
                z.offset = scalar(-U, U);
                cost = cost + point(z.offset);
                bool nonzero = z.offset != 0;
                for (int j = 0; j < 3; j++) {
                    z.angle[j] = a[f.i[(j+1)%3]] + a[f.i[(j+2)%3]];
                    z.side[j] = f.sign[j] * b[f.e[j]];
                    z.bend[j] = f.sign[j] * d[f.e[j]];
                    nonzero |= z.angle[j] || z.side[j] || z.bend[j];
                }
                if (nonzero) lines[h].push_back(z);
            }
            charge = guard(Wide(charge) + cost.mag());
        }
    }

    // Same center-and-secant bound as bridge/stress, allowing one knot per side.
    static void capline(const Affine& z, const std::array<const Side*, 3>& x,
                        const Geometry& geo, const I* bent, const I* direction, I& value,
                        I* cs, I* cr, Z& extra) {
        I l = point(z.offset);
        Z width = 0;
        for (int j = 0; j < 3; j++) {
            if (z.angle[j]) {
                l = l + point(z.angle[j]) * geo.angle[j];
                width = guard(Wide(width) + (point(z.angle[j]) * (geo.ga[j][j] - geo.angle[j])).mag());
            }
            if (z.side[j]) l = l + point(z.side[j]) * x[j]->m;
            if (z.bend[j]) l = l + point(z.bend[j]) * bent[j];
            if (z.side[j] || z.bend[j]) {
                I slope = point(z.side[j]) + point(z.bend[j]) * direction[j];
                width = guard(Wide(width) + (slope * x[j]->h).mag());
            }
        }
        Z u = l.a, r = guard(Wide(width) + l.b - l.a);
        Z d = (u < 0 ? -1 : 1) * U;
        if (z.negative) d = -d;
        else if (std::abs(u) < r) {
            d = div_lo(Wide(u) * U, r);
            Z q = down(Wide(d) * r);
            Z m = std::max(std::abs(u+r) - q, std::abs(u-r) + q + 1);
            extra = guard(Wide(extra) + m - std::abs(u));
        }
        value = value + point(z.negative ? -std::abs(u) : std::abs(u)) + point(d) * (l - point(u));
        for (int j = 0; j < 3; j++) {
            if (z.angle[j]) cs[j] = cs[j] + point(d) * point(z.angle[j]);
            if (z.side[j] || z.bend[j])
                cr[j] = cr[j] + point(d) * (point(z.side[j]) + point(z.bend[j]) * direction[j]);
        }
    }

    Z face(int h, const Face& f, Z eps) {
        Z best = -1000 * U;
        auto visit = [&](auto& visit, std::array<unsigned,3> code) -> void {
            ++orig.visits;
            std::array<const Side*,3> x;
            for (int i = 0; i < 3; i++) {
                check(code[i] > 0 && code[i] < (1u << 18));
                x[i] = rows[i].get(code[i]);
            }
            Geometry z(x);
            if (z.discarded) return;
            Z w[3];
            I value, gradient[3], ignored;
            bool split = z.split;
            for (int i = 0; i < 3 && !split; i++) if (diagonal[f.e[i]]) {
                int j = (i+1)%3, k = (i+2)%3;
                I m[3] = {x[i]->m,x[j]->m,x[k]->m}, d[3] = {x[i]->d,x[j]->d,x[k]->d}, g[3];
                const auto& a = hinge[f.e[i]];
                split = !a.face(m, -f.sign[i], value, nullptr, &ignored) || !a.face(d, -f.sign[i], value, g);
                if (!split)
                    for (int l=0; l<3; l++) gradient[(i+l)%3] = gradient[(i+l)%3] + g[l];
            }
            if (!split) {
                Z extra = 0;
                I cs[3], cr[3], bent[3], direction[3], mu[3];
                for (int i=0; i<3; i++) {
                    I r = point(knot[f.e[i]]);
                    I d = x[i]->d - r;
                    I m = x[i]->m - r;
                    bent[i] = pos(m) + pos(-m);
                    direction[i] = I(d.a>0?U:-U, d.b<0?-U:U);
                }
                for (const auto& a : lines[h]) capline(a, x, z, bent, direction, value, cs, cr, extra);
                for (int i=0; i<3; i++) mu[i] = x[i]->imu + cs[i];
                for (int i=0; i<3; i++) {
                    int j = (i+1)%3, k = (i+2)%3;
                    value = value + x[i]->q + x[i]->mu * z.angle[i];
                    I y = mu[i] * z.g[i][0] + (mu[j]-mu[i]) * z.g[i][1] + (mu[k]-mu[i]) * z.g[i][2];
                    I g = x[i]->dq + x[i]->h * (x[i]->dmu * z.ga[i][i] + y + gradient[i] + cr[i]);
                    w[i] = g.mag();
                    extra = guard(Wide(extra) + w[i]);
                }
                if (z.seed || extra<=eps) best = std::max(best, value.b);
                Z bound = guard(Wide(value.b) + extra);
                if (bound <= best+eps) return;
                if (*std::max_element(code.begin(),code.end()) >= (1u<<17)) {
                    best = std::max(best, bound);
                    return;
                }
            } else for (int i=0;i<3;i++) w[i] = x[i]->h.mag();
            int i = int(std::max_element(w,w+3)-w);
            code[i]*=2;
            visit(visit,code);
            ++code[i];
            visit(visit,code);
        };
        visit(visit,{1,1,1});
        return guard(Wide(best)+eps);
    }

    Z bound(const Graph& g, const curve::InputData<24>& w, const Range* box, I constant, Z eps) {
        I total = -constant-point(charge), lambda[N];
        Priced p[300];
        for (int i=0; i<N; i++) {
            lambda[i] = curve::read(w.lambda[i]);
            total = total + twopi() * lambda[i];
            for (const auto& y : w.y)
                for (auto t : y[i]) total = total - sq(curve::read(t))/2;
        }
        for (int e=0; e<300; e++) {
            auto [i,j,d] = e<E ? g.edge[e] : g.other[e-E];
            for (int l=0; l<13; l++) {
                Wide z = 0;
                for (int r=0; r<24; r++) z += Wide(w.y[l][i][r])*w.y[l][j][r];
                constexpr int denom = 1 << (2*curve::scale-cert::B);
                p[e].h[l] = I(div_lo(z,denom),-div_lo(-z,denom));
            }
            if (e>=E) total = total - point(orig.nonedge(orig.pool(box[e]),p[e],eps/150));
        }
        for (int h=0; h<F; h++) {
            const auto& f = g.face[h];
            curve::Rates m[3];
            for (int i=0; i<3; i++) {
                int e = f.e[i];
                m[i].setup(w.edge[e],lambda[f.i[(i+1)%3]]+lambda[f.i[(i+2)%3]],f.sign[i]);
                rows[i].start(orig.pool(box[e]),p[e],m[i]);
            }
            total = total - point(face(h,f,eps));
        }
        return total.a;
    }
    void verify() {
        std::string word;
        Graph graph;
        check(bool(std::cin >> word) && graph.parse(word));
        int tolerance = int(scalar(1,2000));
        Range box[300];
        int pair[N][N] = {};
        constexpr int limits[] = {0,0,925,1200,1500,1750};
        for (int e=0;e<E;e++) {
            int l = int(scalar(580,1174)), u = int(scalar(l+1,1175));
            box[e]={l,u};
        }
        for (int e=E; e<300; e++) {
            auto [i,j,d] = graph.other[e-E];
            box[e]={limits[std::min(5,d)],2000};
            pair[i][j]=pair[j][i]=e;
        }
        check(scalar(0,0)==0);
        for (int e=0; e<E; e++) {
            std::vector<int> v;
            for (const auto& f:graph.face) for (int j=0;j<3;j++) if(f.e[j]==e) v.push_back(f.i[j]);
            check(v.size()==2);
            int k=pair[v[0]][v[1]];
            check(k>=E);
            Hinge& h=hinge[e];
            h.center=input();h.chord=input();
            for(auto& row:h.r) for(auto& z:row) z=input();
            I norm;
            for(auto& z:h.c){ z=input();norm=norm+sq(z); }
            check(norm.b<=U);
            for(auto& z:h.shift)z=input();
            for(auto& z:h.price){ z=input();check(z.a>=0);diagonal[e]|=z.a>0; }
            if(diagonal[e]) opposite[k].push_back(e);
        }
        I constant=point(scalar(-80*U,80*U))+I(-4,0);
        for(I& c:projection)c=input()+I(-1,1);
        curve::InputData<24> w;
        for(auto& y:w.y)for(auto& row:y)for(auto& z:row)check(bool(std::cin>>z));
        for(auto& z:w.lambda)check(bool(std::cin>>z));
        for(auto& row:w.edge)for(auto& z:row)check(bool(std::cin>>z));
        readLines(graph);
        std::cin>>std::ws;check(std::cin.eof());
        Z m=bound(graph,w,box,constant,U*tolerance/1000000);
        check(next_index==300);
        std::cout<<m<<" "<<orig.visits<<" "<<orig.univ<<" "<<charge<<std::endl;
    }
};
}
int main(){cert::Joint q;q.verify();}
