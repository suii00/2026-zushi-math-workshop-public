// 問題13　サボテンでの二価格の等号と次点。
// 第31巡 extreme/check_critical.cpp の上限伝播を三つの開始条件で検証する。
// 下界の合成と閉路の区間は既報の実装を直接使う。
#ifdef NDEBUG
#error "Assertions are required."
#endif
#include <cstdlib>
#include <functional>
#define CHECK_CACTUS_ALL
#include "../../lean/edge-loss/check_cactus_ears.cpp"

namespace {
Family family;
array<array<Family, 2>, 5> reduced;
constexpr int inf = 10000;

int ceil_residue(int x, int r) {
    if (x == missing) return missing;
    assert(-100 <= x && x <= 100);
    return x + (r + 100 - x) % 5;
}
int floor_residue(int x, int r) {
    assert(-100 <= x && x <= 100);
    return x - (x + 105 - r) % 5;
}
Profile round_up(Profile p, int r) {
    for (int i = 0; i < N; ++i) p.v[i] = ceil_residue(p.v[i], i < S ? r : 2 * r);
    for (int i = S; i < N; ++i) {
        auto [a, b] = slots[i - S];
        p.v[i] = max(p.v[i], p.total(a, b));
    }
    return p;
}

// 一語当たりの和が 1/3 以下となる可能性のある表だけを残す。
// 組の長さは高々四。和が一の場合は単独と二語だけ再確認すればよい。
int classify_price(const Profile& p, int r) {
    auto f = [&](const string& w) { return p.v[index_of(w)]; };
    auto extra = [&](const vector<string>& row) {
        int sum = 0;
        for (const auto& w: row) {
            if (f(w) == missing) return false;
            sum += f(w);
        }
        return 3 * sum > int(row.size());
    };
    if (best_8pattern(p) >= 2 || f("UL") >= 1 || p.v[S + 1] >= 1 ||
        extra({"D", "UC"}) || extra({"UCU", "DL"}) ||
        extra({"DLC", "U", "U"}) || extra({"DD", "U", "U", "UCL"})) return 0;
    assert(p.t == 1);
    if (r == 2) {
        assert(f("U") >= -3);
        if (f("D") >= 2 && f("UCL") >= 2) return 1;
        assert(f("UC") >= 2 && f("DL") >= 2);
        return 2;
    }
    assert(r == 0 && f("D") >= 0);
    if (f("U") >= 0) return 3;
    assert(f("U") >= -5 && f("UC") >= 0 && (f("DLC") >= 5 || f("UCC") >= 5));
    return 4;
}

void verify_prices() {
    assert(family.size() == 487 && W == 17 && S == 34 && N == 40);
    assert(saved[1] == make_pair(string("D"), string("UC")));
    array<int, 5> totals{};
    for (int r = 0; r < 5; ++r) for (const auto& p: family) {
        bool single = p.v[0] != missing;
        if (single && r != 1) continue;
        auto q = round_up(p, r);
        if (!single) ++totals[classify_price(q, r)];
        add_ac(reduced[r][q.t], q);
    }
    cout << "prices";
    for (int t: totals) cout << ' ' << t;
    cout << endl;
}

struct Bound {
    int t, r;
    array<int, S> u;
    Bound(int mandatory, int residue): t(mandatory), r(residue) { u.fill(inf); }
    bool operator<(const Bound& b) const { return tie(t, r, u) < tie(b.t, b.r, b.u); }
    bool permits(const Profile& p) const {
        if (p.t != t) return false;
        for (int i = 0; i < S; ++i)
            if (p.v[i] != missing && p.v[i] > u[i]) return false;
        for (int i = S; i < N; ++i) {
            auto [a, b] = slots[i - S];
            if (p.v[i] != missing && p.v[i] > u[a] + u[b]) return false;
        }
        return true;
    }
    void normalize() {
        for (int i = 0; i < S; ++i) {
            if (u[i] < inf) u[i] = floor_residue(u[i], r);
            if (i % 2) u[i] = min(u[i], u[i - 1]);
            if (u[i] >= 15) u[i] = inf;
        }
    }
};

// 開始条件。後二つは (eta,theta)=(0,1/3),(2/3,1/3)。
Bound first_bound(int kind) {
    Bound b(1, kind ? 2 : 0);
    for (int i = 0; i < S; ++i) {
        const auto& word = words[i / 2];
        auto get = [&](char letter) { return int(count(word.begin(), word.end(), letter)); };
        int p = get('C') - get('D');
        int k = get('C') - get('U') + get('L');
        int q = 2 * k - p;
        assert(abs(p) <= 2 && -1 <= k && k <= 2 && fee[i / 2] == 5 * k);
        if (!kind) b.u[i] = 5 * k;
        else {
            int num = 5 * ((kind == 1 ? 0 : 2) * p + q) + 1;
            int v = (num + 150) / 3 - 50;
            b.u[i] = floor_residue(v, 2);
            assert(3 * b.u[i] <= num && num < 3 * b.u[i] + 15);
        }
    }
    return b;
}

Bound bridge_input(const Bound& parent, const Profile& other, int t, int r, bool left) {
    Bound b(t, r);
    for (auto [k, i, j]: single_rules) {
        if (!left) swap(i, j);
        if (parent.u[k] == inf || other.v[j] == missing) continue;
        b.u[i] = min(b.u[i], parent.u[k] - other.v[j] - 5 * t * other.t);
    }
    b.normalize();
    return b;
}

Bound before_twins(const Bound& outer, const Twin& twin, int t, int r) {
    Bound b(t, r);
    assert(outer.t == 1 && outer.r == (r + 2) % 5);
    for (int a = 0; a < S; ++a) if (outer.u[a] < inf)
        for (int i = 0; i < S; ++i) if (twin.tab[a][i] != missing)
            b.u[i] = min(b.u[i], outer.u[a] - 2 - 5 * (t - 2) - twin.tab[a][i]);
    b.normalize();
    return b;
}

struct Node {
    Bound bound;
    bool singleton;
    set<tuple<int, int, bool>> rules;
};
vector<Node> nodes;
map<Bound, int> ids;
int intern(const Bound& b) {
    int id = int(nodes.size());
    auto [it, fresh] = ids.emplace(b, id);
    if (fresh) nodes.push_back({b, b.r == 1 && b.permits(leaf()), {}});
    return it->second;
}

void propagate() {
    for (int i = 0; i < 3; ++i) assert(intern(first_bound(i)) == i);
    const Twin twin;
    array<size_t, 2> totals{};
    for (size_t id = 0; id < nodes.size(); ++id) {
        auto parent = nodes[id].bound;
        for (bool square: {false, true}) {
            if (square && parent.t) continue;
            for (int r = 0; r < 5; ++r) for (int t: {0, 1}) for (int u: {0, 1}) {
                if (!square && t * (1 - u) != parent.t) continue;
                int s = (parent.r + 10 - r - 2 * square) % 5;
                for (const auto& q: reduced[s][u]) {
                    auto left = bridge_input(parent, square ? twin(q) : q, t, r, true);
                    for (const auto& p: reduced[r][t]) if (left.permits(p)) {
                        auto right = bridge_input(parent, p, square ? 1 : u, (s + 2 * square) % 5, false);
                        if (square) right = before_twins(right, twin, u, s);
                        if (!right.permits(q)) continue;
                        int a = intern(left), b = intern(right);
                        if (nodes[id].rules.emplace(a, b, square).second) ++totals[square];
                    }
                }
            }
        }
    }
    cout << "conditions " << nodes.size() << " joins " << totals[0] << ' ' << totals[1] << endl;
}

// 上限が緩いものを残す。閉路を切ったときの証明には余りを使わない。
vector<Bound> maximal;
bool strong(const Profile& p) {
    for (const auto& b: maximal) if (b.permits(p)) return false;
    return covers(family, p);
}
Profile count_cycle(const Profile& p) { return p; }
}

namespace guarded {
const auto covers = [](const Family& f, const Profile& p) {
    return &f == &family ? strong(p) : ::covers(f, p);
};
#include "../../lean/edge-loss/cactus_intervals.hpp"
}

namespace {
void verify_cycles() {
    for (const auto& a: nodes) {
        bool keep = true;
        for (const auto& b: nodes) {
            auto& x = a.bound;
            auto& y = b.bound;
            if (x.t == y.t && x.u != y.u &&
                equal(x.u.begin(), x.u.end(), y.u.begin(), less_equal<int>())) {
                keep = false;
                break;
            }
        }
        if (keep) maximal.push_back(a.bound);
    }
    Family paths;
    auto e = leaf();
    auto triple = merge_at_root(e, merge_at_root(e, e));
    for (auto q = triple; !covers(paths, q); q = merge_at_root(e, q)) paths.push_back(q);
    assert(covers(paths, triple));
    for (const auto& q: paths) assert(covers(paths, merge_at_root(e, q)));
    paths.push_back(e);
    for (const auto& p: family) for (const auto& q: paths) assert(strong(cycle(p, q)));
    cout << "maximal " << maximal.size() << " bare " << family.size() * paths.size() << endl;
    guarded::Cycles cycles(family, {});
    assert(cycles.check());
}

enum class Shape { e, A, B, w, W, Y, Z, P, Q, R, bad, unknown };
Shape combine(Shape a, Shape b, bool square, int s) {
    using enum Shape;
    if (!square && a == e && b == B) return A;
    if (a == bad || (!square && s >= 3)) return bad;
    if (!square) {
        if (a == e && b == A) return w;
        if (a == w && b == A) return W;
        if (a == e && b == W) return Z;
        if (a == e && b == Z) return Y;
        if (a == e && b == e) return P;
        if (a == Y && b == Z) return Q;
        if (a == Q && b == Z) return R;
        if (a == Y && b == e) return B;
        if ((a == P || a == R) && b == Z) return B;
    } else {
        if (a == e && (b == e || b == W)) return B;
        if (a == e && b == Y) return w;
        if (a == w && b == Y) return W;
    }
    return unknown;
}

void verify_shapes() {
    const size_t n = nodes.size();
    vector<bool> possible(n), admits(n);
    using enum Shape;
    vector<set<Shape>> tags(n);
    for (size_t i = 0; i < n; ++i) if (nodes[i].singleton) {
        tags[i].insert(e);
        possible[i] = true;
    }
    for (bool change = true; change;) {
        change = false;
        for (size_t i = 0; i < n; ++i) if (!possible[i])
            for (auto [a, b, square]: nodes[i].rules) if (possible[a] && possible[b]) {
                change = possible[i] = true;
                break;
            }
    }
    for (size_t i = 0; i < n; ++i)
        for (auto [a, b, square]: nodes[i].rules)
            if (!square && possible[a] && possible[b] && nodes[b].bound.r >= 3)
                admits[i] = true;
    auto step = [&](bool check) {
        bool change = false;
        for (size_t i = 0; i < n; ++i) for (auto [a, b, square]: nodes[i].rules) {
            if (possible[a] && possible[b]) {
                assert(possible[i]);
                if (!square && nodes[b].bound.r >= 3) assert(admits[i]);
            }
            auto left = tags[a], right = tags[b];
            for (auto x: left) for (auto y: right) {
                Shape z = combine(x, y, square, nodes[b].bound.r);
                if (z == bad && !admits[i]) continue;
                if (check) assert(tags[i].contains(z));
                else if (tags[i].insert(z).second) change = true;
            }
        }
        return change;
    };
    while (step(false)) {}
    step(true);
    assert(tags[0] == set<Shape>{A});
    assert(tags[1].empty());
    assert(tags[2] == set<Shape>{Z});
    cout << "possible " << count(possible.begin(), possible.end(), true)
         << " admit " << count(admits.begin(), admits.end(), true) << " starts A empty Z" << endl;
}
}

int main() {
    if (check_cactus_ears(family)) return 1;
    verify_prices();
    propagate();
    verify_cycles();
    verify_shapes();
}
