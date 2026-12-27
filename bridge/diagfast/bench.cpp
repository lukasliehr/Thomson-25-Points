#include "fine.h"
#include <iomanip>

static double option(const char* key, double fallback) {
    auto* p = getenv(key);
    return p ? atof(p) : fallback;
}
static double cpu() { return double(clock()) / CLOCKS_PER_SEC; }

int main(int argc, char** argv) {
    assert(argc >= 4);
    string prefix = argv[1], out = argv[2], init = argv[3], word;
    ifstream input(prefix + ".domain");
    input >> word;
    Interval box[E];
    for (auto& b : box) {
        int l,h;
        input >> l >> h;
        b = {l * .001, h * .001};
    }
    auto qp = make_unique<Fine>();
    auto& q = *qp;
    if (!input || !q.build(word, prefix + ".ref")) return 2;
    q.region(box);
    Params p;
    if (!ifstream(init, ios::binary).read((char*)&p, sizeof p)) return 3;
    q.load(p);
    int rounds = option("ROUNDS", 24), steps = option("STEPS", 150);
    double sig0 = option("START", 1e-5), sig1 = option("END", 7e-7);
    auto run = [&](string key, int n, int steps, double start, double end, bool quiet) {
        auto begin = cpu();
        double calc = 0, search = 0, score = 0;
        for (int i = 0; i <= n; i++) {
            double t = cpu();
            score = q.rescore(true, i != n);
            search += cpu() - t;
            if (i == n) break;
            if (!quiet && i % 5 == 0) cout << "round " << i << " quick " << score << endl;
            q.prox = option("PROX", .0004) + option("PROX0", 0) * pow(.8,i);
            t = cpu();
            q.fit(start * pow(end / start, i / max(1., n - 1.)), steps);
            calc += cpu() - t;
        }
        double beta = 0;
        for (double z : q.beta) beta += z;
        cout << setprecision(9) << key << " score " << score << " beta " << beta << " cpu " << cpu()-begin
             << " fit " << calc << " maxima " << search << endl;
    };
    run(out + ".base", rounds, steps, sig0, sig1, !option("LOUD", 0));
    // Generating the refit starts from a copy keeps sampling histories identical.
    ofstream(out + ".raw", ios::binary).write((char*)&q.par, sizeof p);
    auto base = q.x;
    vector<Fine::Sample> raw[F];
    int windows[NE][2];
    memcpy(windows,q.window,sizeof windows);
    for (int f = 0; f < F; f++) raw[f] = q.sel[f];
    int stage = q.round;
    for (int i = 4; i < argc; i++) {
        q.x = base;
        q.round = stage;
        memcpy(q.window,windows,sizeof windows);
        for (int f = 0; f < F; f++) q.sel[f] = raw[f];
        q.diagAttach({});
        q.diagScale = option("SCALE", 1.);
        q.diagInit(atoi(argv[i]), option("SIG", 2.e-6), option("RIDGE", .001), option("OFFSET", .09));
        string suffix = out + ".d" + argv[i];
        run(suffix, option("ROUND2", 28), option("STEP2", 170), option("START2", 6e-6), option("END2", 6e-7), !option("LOUD", 0));
        ofstream(suffix + ".raw", ios::binary).write((char*)&q.par, sizeof p);
        ofstream meta(suffix + ".geom");
        meta << setprecision(17) << q.diagState.count << '\n';
        for (auto& h : q.diagState.edge) {
            meta << h.other << " " << h.a0 << " " << h.c;
            for (auto& row : h.r) for (double x : row) meta << " " << x;
            for (double x : h.axis) meta << " " << x;
            for (double x : h.shift) meta << " " << x;
            for (double x : h.knots) meta << " " << x;
            for (double x : h.eta) meta << " " << x;
            meta << '\n';
        }
    }
}
