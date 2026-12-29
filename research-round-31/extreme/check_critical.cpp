// Necessary conditions for equality in the rooted cactus inequality.
// Uses the same move generator and the same profiles as CactusAll.md.
#ifdef NDEBUG
#error "Assertions must be enabled"
#endif
#define CHECK_CACTUS_ALL
#include "../../lean/edge-loss/check_cactus_ears.cpp"

namespace {
constexpr int infinity = 100000;
int up(int x, int r) {
    if (x == missing) return missing;
    assert(-100 <= x && x <= 100);
    return x + (r - x + 100) % 5;
}

// If a word has a realization, its true maximum must not exceed the
// corresponding entry. An unavailable word is unconstrained.
struct Test {
    int t, r;
    array<int,S> u;
    Test(int mandatory, int residue) : t(mandatory), r(residue) {
        u.fill(infinity);
    }
    bool operator<(const Test &b) const {
        return tie(t,r,u) < tie(b.t,b.r,b.u);
    }
    bool accepts(const Profile &p) const {
        if (p.t != t) return false;
        for (int i = 0; i < S; ++i)
            if (p.v[i] != missing && p.v[i] > u[i]) return false;
        for (int k = S; k < N; ++k) {
            auto [a,b] = slots[k-S];
            if (p.v[k] != missing && p.v[k] > u[a] + u[b]) return false;
        }
        return true;
    }
    void normalize() {
        for (int i = 0; i < S; ++i) {
            if (u[i] < infinity) {
                assert(-100 <= u[i] && u[i] <= 100);
                u[i] -= (u[i] - r + 105) % 5;
            }
            if (i%2) u[i] = min(u[i],u[i-1]);
            if (u[i] >= 15) u[i] = infinity;
        }
    }
};

// Propagate an upper bound across one bridge using a fixed lower
// bound for the other side. Only single-word rules are needed here.
Test inverse_bridge(const Test &parent, const Profile &other, int t, int r, bool left) {
    Test z(t,r);
    int gain = 5 * other.t * t;
    for (auto [k,i,j] : single_rules) {
        int a = left ? i : j, b = left ? j : i;
        if (parent.u[k] != infinity && other.v[b] != missing)
            z.u[a] = min(z.u[a],parent.u[k] - other.v[b] - gain);
    }
    z.normalize();
    return z;
}

Test inverse_twin(const Test &outer, const Twin &twin, int t, int r) {
    Test z(t,r);
    assert(outer.t == 1 && outer.r == (r+2)%5);
    for (int a = 0; a < S; ++a) if (outer.u[a] != infinity)
        for (int i = 0; i < S; ++i) if (twin.tab[a][i] != missing)
            z.u[i] = min(z.u[i],outer.u[a] - 2 - 5*(t-2) - twin.tab[a][i]);
    z.normalize();
    return z;
}

Family base;
array<array<Family,2>,5> representatives;
void prepare() {
    for (int r = 0; r < 5; ++r) {
        for (Profile p : base) {
            if (p.v[0] != missing && r != 1) continue;
            for (int i = 0; i < N; ++i) p.v[i] = up(p.v[i],i < S ? r : 2*r);
            for (int k = S; k < N; ++k) {
                auto [a,b] = slots[k-S];
                p.v[k] = max(p.v[k],p.total(a,b));
            }
            add_ac(representatives[r][p.t],p);
        }
        cout << "residue " << r << " representatives " << representatives[r][0].size()
             << " " << representatives[r][1].size() << '\n';
    }
}

using Rule = tuple<int,int,bool>; // left, right, true for a square
struct State {
    Test test;
    bool leaf_ok;
    set<Rule> rules;
};
vector<State> states;
map<Test,int> ids;
int register_test(const Test &z) {
    if (ids.contains(z)) return ids.at(z);
    int id = static_cast<int>(states.size());
    ids[z] = id;
    states.push_back({z,z.r == 1 && z.accepts(leaf()),{}});
    return id;
}

// Include all possible children, allowing every choice of representative.
void generate_tests() {
    Test start(1,0);
    for (int i = 0; i < S; ++i) start.u[i] = fee[i/2];
    register_test(start);
    const Twin twin;
    size_t bridges = 0, squares = 0;
    for (size_t id = 0; id < states.size(); ++id) {
        const Test parent = states[id].test;
        set<Rule> found;
        for (bool square : {false,true}) {
            if (square && parent.t) continue;
            for (int r = 0; r < 5; ++r) for (int i : {0,1}) for (int j : {0,1}) {
                if (!square && i*(1-j) != parent.t) continue;
                int k = (parent.r + 10 - r - (square ? 2 : 0)) % 5;
                for (const auto &q : representatives[k][j]) {
                    Test left = inverse_bridge(parent,square ? twin(q) : q,i,r,true);
                    for (const auto &p : representatives[r][i]) if (left.accepts(p)) {
                        Test right = inverse_bridge(parent,p,square ? 1 : j,
                                                    square ? (k+2)%5 : k,false);
                        if (square) right = inverse_twin(right,twin,j,k);
                        if (!right.accepts(q)) continue;
                        int a = register_test(left);
                        int b = register_test(right);
                        found.emplace(a,b,square);
                    }
                }
            }
        }
        for (const auto &[a,b,square] : found) {
            assert((states[a].test.r + states[b].test.r + 2*square)%5 == parent.r);
            if (square) ++squares;
            else ++bridges;
        }
        states[id].rules = std::move(found);
    }
    cout << "tests " << states.size() << " bridges " << bridges << " squares " << squares << '\n';
}

// A profile is safe if it violates every applicable test. We may ignore
// residue and discard tests whose accepted set is contained in another.
vector<Test> maximal;
void prune() {
    for (const auto &s : states) {
        const Test &x = s.test;
        bool keep = true;
        for (const auto &other : states) {
            const Test &y = other.test;
            if (x.t != y.t || x.u == y.u) continue;
            if (equal(x.u.begin(),x.u.end(),y.u.begin(),less_equal<int>())) {
                keep = false;
                break;
            }
        }
        if (keep) maximal.push_back(x);
    }
    cout << "maximal " << maximal.size() << '\n';
}

bool strong(const Profile &p) {
    for (const auto &test : maximal) if (test.accepts(p)) return false;
    return covers(base,p);
}

Profile count_cycle(const Profile &p) { return p; }
} // namespace

// Recheck the previous interval certificate. Only comparisons with the
// base family demand two tests here. The cache of right-hand inputs
// still uses ordinary componentwise comparison.
namespace guarded {
const auto covers = [](const Family &f, const Profile &p) {
    return &f == &base ? strong(p) : ::covers(f,p);
};
#include "../../lean/edge-loss/cactus_intervals.hpp"
} // namespace guarded

namespace {
void other_cycles() {
    auto e = leaf();
    Family paths;
    for (auto p = merge_at_root(e,merge_at_root(e,e)); !covers(paths,p);
         p = merge_at_root(e,p))
        paths.push_back(p);
    assert(covers(paths,merge_at_root(e,merge_at_root(e,e))));
    for (const auto &p : paths) assert(covers(paths,merge_at_root(e,p)));
    paths.push_back(e);  // bare triangles
    for (const auto &p : base) for (const auto &q : paths) assert(strong(cycle(p,q)));
    cout << "bare cycle checks " << paths.size()*base.size() << '\n';
    guarded::Cycles cycles(base,{});
    assert(cycles.check());
}
} // namespace

namespace {
// The tag bad certifies an incident bridge on whose far side the order
// is 3 or 4 modulo 5. It can be discarded in a state permitting no such
// last bridge. Unknown shapes are retained.
enum class Shape { e, A, B, w, W, Y, Z, P, Q, R, bad, unknown };
Shape combine(Shape x, Shape y, bool square, int r) {
    using enum Shape;
    if (!square && x == e && y == B) return A;
    if (x == bad || (!square && r >= 3)) return bad;
    if (square) {
        if (x == e && (y == e || y == W)) return B;
        if (x == e && y == Y) return w;
        if (x == w && y == Y) return W;
    } else {
        if (x == e && y == A) return w;
        if (x == w && y == A) return W;
        if (x == e && y == W) return Z;
        if (x == e && y == Z) return Y;
        if (x == e && y == e) return P;
        if (x == Y && y == Z) return Q;
        if (x == Q && y == Z) return R;
        if (x == Y && y == e) return B;
        if ((x == P || x == R) && y == Z) return B;
    }
    return unknown;
}

void classify() {
    using enum Shape;
    const size_t n = states.size();
    vector<bool> live(n);
    for (size_t i = 0; i < n; ++i) live[i] = states[i].leaf_ok;
    for (bool changed = true; changed;) {
        changed = false;
        for (size_t i = 0; i < n; ++i) if (!live[i])
            for (auto [a,b,square] : states[i].rules) if (live[a] && live[b]) {
                live[i] = changed = true;
                break;
            }
    }
    vector<bool> admits(n);
    vector<set<Shape>> tags(n);
    for (size_t i = 0; i < n; ++i) {
        if (states[i].leaf_ok) tags[i].insert(e);
        for (auto [a,b,square] : states[i].rules)
            if (!square && live[a] && live[b] && states[b].test.r >= 3) admits[i] = true;
    }
    auto update = [&](bool check) {
        bool changed = false;
        for (size_t i = 0; i < n; ++i)
            for (auto [a,b,square] : states[i].rules) {
                const auto left = tags[a], right = tags[b];
                for (auto x : left) for (auto y : right) {
                    auto z = combine(x,y,square,states[b].test.r);
                    if (z == bad && !admits[i]) continue;
                    if (check) assert(tags[i].contains(z));
                    else if (tags[i].insert(z).second) changed = true;
                }
            }
        return changed;
    };
    while (update(false)) {}
    update(true);
    for (size_t i = 0; i < n; ++i) {
        if (states[i].leaf_ok) assert(live[i] && tags[i].contains(e));
        for (auto [a,b,square] : states[i].rules) if (live[a] && live[b]) {
            assert(live[i]);
            if (!square && states[b].test.r >= 3) assert(admits[i]);
        }
    }
    assert(tags[0] == set<Shape>{A});
    cout << "productive " << count(live.begin(),live.end(),true)
         << " bridge_allowed " << count(admits.begin(),admits.end(),true)
         << " root A only\n";
}
} // namespace

int main() {
    if (check_cactus_ears(base)) return 1;
    prepare();
    generate_tests();
    prune();
    other_cycles();
    classify();
}
