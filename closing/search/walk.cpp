// Discovery only. Depth-first search for a cover of one region with the bound of fine.h.
//
// usage: walk DIR GOAL SECONDS WORD NAME REFERENCES     score the region NAME and all its parts
//        walk --score DIR WORD REFERENCES < names       print accurate scores of stored regions
//
// State in DIR: NAME.node is "S edge cut" or "L score". NAME.raw holds the parameters of a closed region or the starting
// parameters of an open one. Regions not reached within SECONDS of processor time are printed as "todo".
//
// The bound of a region is converged first. Cuts pass through the mean of the relaxed optimum on the edges where it is spread
// most. Several are tried on both parts and compared by the expected number of regions below them. If only one part closes,
// the cut is moved so that this part takes as much as its parameters, or refitted ones, allow.
#include "fine.h"
#include <ctime>
#include <filesystem>
#include <iomanip>
#include <pthread.h>

struct Estimate {
    Params p;
    double score;
};
struct Cut {
    int e, t;  // edge and thousandths of its length
};

static string dir;
static double goal, limit_s, start_ms;
static Interval box[E];
static unique_ptr<Fine> Q;

static int setting(const char* name, int fallback) {
    auto* s = getenv(name);
    return s ? atoi(s) : fallback;
}
static const int TRIALS = setting("TRIALS", 6);  // cuts tried at gap .003 to .006, more above and fewer below
static const bool SINGLE = setting("SINGLE", 0);  // stop after one region

static double now() { return 1000. * clock() / CLOCKS_PER_SEC; }
static bool late() { return (now() - start_ms) * .001 > limit_s; }

// Rough number of regions below a given gap
static double size_of(double gap) { return gap <= 0 ? 1 : max(1.5, pow(2., (gap + .002) / .0042)); }

static void save(const string& name, const Estimate& s) {
    ofstream(dir + "/" + name + ".raw", ios::binary).write((const char*)&s.p, sizeof s.p);
}
static bool load(const string& name, Params& p) {
    ifstream in(dir + "/" + name + ".raw", ios::binary);
    return in.read((char*)&p, sizeof p) && in.peek() == EOF;
}
static void node(const string& name, const string& text) {
    string file = dir + "/" + name + ".node";
    ofstream(file + ".tmp") << text << endl;
    filesystem::rename(file + ".tmp", file);
}
// Intervals of a region from the cuts above it
static bool constraints(string name) {
    for (auto& b : box) b = {.5838, 1.175};
    while (name.back() != '_') {
        int side = name.back() - '0', e, t;
        name.pop_back();
        string kind;
        ifstream in(dir + "/" + name + ".node");
        if (!(in >> kind >> e >> t) || kind != "S") return false;
        if (side)
            box[e].a = max(box[e].a, t * .001);
        else
            box[e].b = min(box[e].b, t * .001);
    }
    return true;
}

// Samples persist between fits. The smoothing decreases geometrically from first to last.
static Estimate fit(const Params& start, int rounds, int steps, double first, double last) {
    Estimate best{start, -9};
    Q->region(box);
    Q->prune();
    Q->load(start);
    for (int j = 0; j <= rounds; j++) {
        bool quick = j < rounds;
        double t = Q->rescore(24, quick);
        if (quick && t >= goal) {
            quick = false;
            t = Q->rescore(24);
        }
        if (!quick && t > best.score) best = {Q->par, t};
        if (t < -90 || j == rounds || best.score >= goal) break;
        Q->prox = .0004;
        Q->fit(first * pow(last / first, double(j) / max(1, rounds - 1)), steps);
    }
    return best;
}
static void polish(Estimate& s, int steps) {
    if (s.score >= goal || s.score <= goal - .0015) return;
    auto t = fit(s.p, 8, steps, 4e-6, 3e-7);
    if (t.score > s.score) s = t;
}
static Estimate converge(const Params& start, bool whole) {
    auto s = whole ? fit(start, 30, 150, 1e-4, 1e-6) : fit(start, 8, 90, 1e-5, 1e-6);
    for (int k = 0; k < 3 && s.score < goal - .006; k++) {
        auto t = fit(s.p, 3, 120, 2e-6, 1e-6);
        double gain = t.score - s.score;
        if (gain > 0) s = t;
        if (gain < 1.5e-4) break;
    }
    polish(s, 150);
    return s;
}

static void restrict_to(Cut c, int side, const Interval& whole) {
    box[c.e] = whole;
    (side ? box[c.e].a : box[c.e].b) = c.t * .001;
}
static vector<Cut> candidates(const Params& p) {
    Q->region(box);
    Q->prune();
    Q->load(p);
    for (int j = 0; j < 3; j++) {
        Q->rescore(24, true);
        Q->prox = .0004;
        Q->fit(1.5e-6, 40);
    }
    vector<Cut> out;
    for (auto& z : Q->spread(1.5e-6)) {
        auto b = box[z.e];
        int t = int(round(100 * z.mean)) * 10;
        t = max(t, int(round(100 * b.a + 2)) * 10);
        t = min(t, int(round(100 * b.b - 2)) * 10);
        if (t > 1000 * b.a + 10 && t < 1000 * b.b - 10) out.push_back({z.e, t});
    }
    return out;
}
static Cut choose(const vector<Cut>& cuts, const Estimate& s) {
    double gap = goal - s.score, least = 1e300;
    int n = gap > .018 ? 4 * TRIALS : gap > .011 ? 3 * TRIALS : gap > .006 ? 2 * TRIALS : gap > .003 ? TRIALS : max(1, TRIALS / 2);
    n = min<int>(n, cuts.size());
    Cut best = cuts.front();
    for (int i = 0; i < n && n > 1; i++) {
        auto whole = box[cuts[i].e];
        double v = 0;
        for (int side = 0; side < 2 && v < least; side++) {
            restrict_to(cuts[i], side, whole);
            v += size_of(goal - fit(s.p, 3, 50, 4e-6, 1.5e-6).score);
        }
        box[cuts[i].e] = whole;
        if (v < least) {
            least = v;
            best = cuts[i];
        }
    }
    return best;
}
// One part of the cut is closed. Enlarge it and fit the other part again.
static void slide(Cut& c, Estimate* part, int closed, const Interval& whole) {
    int limit = closed ? int(ceil(100 * whole.a + 1.5)) * 10 : int(floor(100 * whole.b - 1.5)) * 10, t = c.t;
    auto beyond = [&](int d) { return closed ? max(limit, t - d) : min(limit, t + d); };
    auto advance = [&] {
        while (t != limit) {
            int next = beyond(10);
            restrict_to({c.e, next}, closed, whole);
            Q->region(box);
            Q->load(part[closed].p);
            double score = Q->rescore(0);
            if (score < goal) return;
            part[closed].score = score;
            t = next;
        }
    };
    advance();
    for (int step : {30, 20}) {
        if (t == limit) break;
        int next = beyond(step);
        restrict_to({c.e, next}, closed, whole);
        auto s = fit(part[closed].p, 5, 100, 6e-6, 1e-6);
        if (s.score < goal) break;
        part[closed] = s;
        t = next;
        advance();
    }
    if (t == c.t) return;
    c.t = t;
    restrict_to(c, 1 - closed, whole);
    part[1 - closed] = fit(part[1 - closed].p, 5, 110, 8e-6, 1e-6);
    polish(part[1 - closed], 200);
}

static void walk(const string& name, Estimate& s, bool fitted) {
    if (late()) {
        save(name, s);
        cout << "todo " << name << endl;
        return;
    }
    if (!fitted && s.score < goal) s = converge(s.p, name.back() == '_');
    if (s.score >= goal) {
        ostringstream text;
        text << "L " << setprecision(12) << s.score;
        save(name, s);
        node(name, text.str());
        cout << "leaf " << name << " " << s.score << endl;
        return;
    }
    auto cuts = candidates(s.p);
    if (cuts.empty() || name.size() > 90) {
        save(name, s);
        cout << "stuck " << name << " " << s.score << endl;
        return;
    }
    Cut c = choose(cuts, s);
    auto whole = box[c.e];
    auto part = make_unique<Estimate[]>(2);
    for (int side = 0; side < 2; side++) {
        restrict_to(c, side, whole);
        part[side] = converge(s.p, false);
    }
    bool closed[2] = {part[0].score >= goal, part[1].score >= goal};
    if (closed[0] != closed[1]) slide(c, part.get(), closed[1], whole);
    save(name + "0", part[0]);
    save(name + "1", part[1]);
    node(name, "S " + to_string(c.e) + " " + to_string(c.t));
    filesystem::remove(dir + "/" + name + ".raw");
    cout << "split " << name << " " << s.score << " edge " << c.e << " at " << c.t << " parts " << part[0].score << " " << part[1].score
         << endl;
    for (int side = 0; side < 2 && !SINGLE; side++) {
        restrict_to(c, side, whole);
        walk(name + char('0' + side), part[side], true);
    }
    box[c.e] = whole;
}

static int run(int argc, char** argv) {
    bool scores = argc == 5 && string(argv[1]) == "--score";
    if (!scores && argc != 7) return 2;
    dir = argv[scores ? 2 : 1];
    Q = make_unique<Fine>();
    if (!Q->build(argv[scores ? 3 : 4], argv[scores ? 4 : 6])) return 3;
    auto s = make_unique<Estimate>();
    auto score = [&](const string& name) {
        if (!constraints(name) || !load(name, s->p)) return false;
        Q->region(box);
        Q->load(s->p);
        s->score = Q->rescore(0);
        return true;
    };
    string name;
    if (scores) {
        while (cin >> name) {
            if (!score(name)) return 4;
            cout << name << " " << setprecision(10) << s->score << endl;
        }
        return 0;
    }
    goal = atof(argv[2]);
    limit_s = atof(argv[3]);
    name = argv[5];
    start_ms = now();
    if (!score(name)) return 4;
    walk(name, *s, false);
    cout << "end " << (now() - start_ms) * .001 << endl;
    return 0;
}

// Every level of the recursion keeps parameter sets on the stack.
struct Arguments {
    int argc;
    char** argv;
    int code;
};
static void* body(void* p) {
    auto* a = (Arguments*)p;
    a->code = run(a->argc, a->argv);
    return nullptr;
}
int main(int argc, char** argv) {
    Arguments a{argc, argv, 0};
    pthread_attr_t attr;
    pthread_t id;
    pthread_attr_init(&attr);
    if (pthread_attr_setstacksize(&attr, size_t(1) << 30) || pthread_create(&id, &attr, body, &a)) return 5;
    pthread_join(id, nullptr);
    return a.code;
}
