// Standalone certified proof of:
//   1. Complete equality classification for unicyclic components:
//        5 * d(A, x) <= |A| - 1  for every rooted unicyclic (A, x) except the
//        5-vertex square branch (where 5 * d = |A| = 5).
//   2. Extension of SmallFans.md Section 1's 8-pattern cyclic inequality to all
//        trees of order >= 2 and all non-square unicyclic graphs of order >= 3.
//   3. Exact 2^15 state-space verification of the 15-vertex bicyclic (beta_1 = 2)
//        and tricyclic (beta_1 = 3) equality graphs achieving 5 * d = |A| = 15
//        and 8-pattern maximum 0.

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <deque>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {
using namespace std;
#ifdef CHECK_CACTUS_ORDER
constexpr int W = 19;
#elif defined(CHECK_CACTUS_EARS)
constexpr int W = 17;
#else
constexpr int W = 16;
#endif
constexpr int S = 2 * W, N = S + 6, missing = -1000;
const array<string, W> words = {
    "", "D", "U", "DC", "DD", "DL", "DU", "UC",
    "UD", "UL", "DLC", "UCC", "UCD", "UCL", "UCU", "UCUC",
#ifdef CHECK_CACTUS_EARS
    "DUC",
#endif
#ifdef CHECK_CACTUS_ORDER
    "DDD", "DLL",
#endif
};
const array<pair<string, string>, N - S> saved = {{
    {"D", "U_"}, {"D", "UC"}, {"D", "UCU_"},
    {"U_", "DD"}, {"U_", "DL"}, {"U_", "DL_"}
}};
array<int, W> fee{};
array<pair<int, int>, N - S> slots{};

int index_of(string s) {
    bool empty_root = s.ends_with('_');
    if (empty_root) s.pop_back();
    auto it = find(words.begin(), words.end(), s);
    assert(it != words.end());
    return 2 * static_cast<int>(it - words.begin()) + empty_root;
}

set<string> expand(string w, size_t limit) {
    set<string> all;
    vector<string> todo{w};
    while (!todo.empty()) {
        string a = todo.back();
        todo.pop_back();
        if (!all.insert(a).second || a.size() + 2 > limit) continue;
        for (size_t i = 0; i <= a.size(); ++i) {
            auto insert_loop = [&](bool full) {
                todo.push_back(a.substr(0, i) + (full ? "DC" : "CD") + a.substr(i));
            };
            insert_loop(i == 0 || a[i - 1] == 'C');
            if (i < a.size()) insert_loop(a[i] != 'C');
        }
    }
    return all;
}

using Triple = array<int, 3>;
using Double = array<int, 5>;
vector<Triple> single_rules;
vector<Double> double_rules;

void join(const string &a, const string &b, string c, int i, int j,
          set<Triple> &rules) {
    if (a.size() < b.size() || c.size() + a.size() - b.size() > 4) return;
    if (b.empty()) {
        c += a;
        auto it = find(words.begin(), words.end(), c);
        if (it != words.end())
            rules.insert({static_cast<int>(it - words.begin()), i, j});
        return;
    }
    join(a.substr(1), b, c + a[0], i, j, rules);
    const string pair_s = a.substr(0, 1) + b[0];
    if (pair_s == "DD") c += 'U';
    else if (pair_s == "DC") c += 'L';
    else if (pair_s != "CU" && pair_s != "DL" && pair_s != "LD" && pair_s != "UC") return;
    join(a.substr(1), b.substr(1), c, i, j, rules);
}

void build_rules() {
    array<set<string>, W> left, right;
    for (int i = 0; i < W; ++i) {
        left[i] = expand(words[i], 10);
        right[i] = expand(words[i], 6);
        for (char letter : words[i])
            fee[i] += letter == 'U' ? -5 : letter == 'D' ? 0 : 5;
    }
    set<Triple> rules;
    for (int i = 0; i < W; ++i)
        for (int j = 0; j < W; ++j)
            for (auto &a : left[i])
                for (auto &b : right[j])
                    join(a, b, "", i, j, rules);

    array<vector<pair<int, int>>, S> inputs;
    for (auto [k, i, j] : rules) {
        inputs[2 * k].push_back({2 * i + 1, 2 * j});
        inputs[2 * k].push_back({2 * i, 2 * j + 1});
        inputs[2 * k + 1].push_back({2 * i + 1, 2 * j});
    }
    for (int k = 0; k < S; ++k)
        for (auto [i, j] : inputs[k])
            single_rules.push_back({k, i, j});
    map<pair<int, int>, int> ids;
    for (int k = S; k < N; ++k) {
        auto [a, b] = saved[k - S];
        int x = index_of(a), y = index_of(b);
        slots[k - S] = minmax(x, y);
        ids.emplace(slots[k - S], k);
    }
    auto encode = [&](int x, int y) -> pair<int, int> {
        auto it = ids.find(minmax(x, y));
        if (it != ids.end()) return {it->second, -1};
        return minmax(x, y);
    };
    set<Double> pairs;
    for (int k = 0; k < N; ++k) {
        auto [i, j] = k < S ? pair{k, k} : slots[k - S];
        for (auto [x1, y1] : inputs[i])
            for (auto [x2, y2] : inputs[j]) {
                auto [a, b] = encode(x1, x2);
                auto [c, d] = encode(y1, y2);
                if (b < 0 || d < 0) pairs.insert({k, a, b, c, d});
            }
    }
    double_rules.assign(pairs.begin(), pairs.end());
}

// Some cactus certificates widen one of these bounds before generation.
int negative_limit = 16, positive_limit = 8;

struct Profile {
    int t = 0;
    array<int, N> v;
    Profile() { v.fill(missing); }
    int total(int i, int j) const {
        if (j < 0) return v[i];
        if (v[i] == missing || v[j] == missing) return missing;
        return v[i] + v[j];
    }
    void normalize() {
        for (int k = S; k < N; ++k) {
            auto [i, j] = slots[k - S];
            v[k] = max(v[k], total(i, j));
        }
        for (int i = 0; i < N; ++i) {
            int scale = i < S ? 1 : 2;
            v[i] = v[i] < -negative_limit * scale ? missing : min(v[i], positive_limit * scale);
        }
    }
    bool good1_single() const {
        for (int i = 0; i < W; ++i)
            if (v[2 * i] > fee[i]) return true;
        return false;
    }
    bool good1() const {
        if (good1_single()) return true;
        for (int k = S; k < N; ++k) {
            auto [i, j] = slots[k - S];
            if (v[k] > fee[i / 2] + fee[j / 2]) return true;
        }
        return false;
    }
};

// Sound lower bound on max_{row in PATTERNS} sum_{w in row} f_w(A).
// Every row has total fee 0, so sum f_w(A) >= 1 <=> 5 * sum a(w) < m * |A|.
int best_8pattern(const Profile &p) {
    assert(saved[0].first == "D" && saved[0].second == "U_");
    assert(saved[1].first == "D" && saved[1].second == "UC");
    assert(saved[4].first == "U_" && saved[4].second == "DL");
    assert(saved[5].first == "U_" && saved[5].second == "DL_");
    auto s = [&](const string &w) { return p.v[index_of(w)]; };
    auto sv = [&](int k) { return p.v[S + k]; };
    auto add2 = [](int a, int b) { return (a == missing || b == missing) ? missing : a + b; };
    auto add3 = [&](int a, int b, int c) { return add2(add2(a, b), c); };
    auto add4 = [&](int a, int b, int c, int d) { return add2(add3(a, b, c), d); };

    int best = missing;
    best = max(best, s("UL"));                                     // UL
    best = max(best, max(add2(s("UC"), s("D")), sv(1)));           // UC, D
    best = max(best, add2(s("UCU"), s("DL")));                     // UCU, DL
    best = max(best, add3(s("UCUC"), s("D"), s("D")));             // UCUC, D, D
    best = max(best, add3(s("UCD"), s("DC"), s("U")));             // UCD, DC, U
    best = max(best, add3(s("UC"), s("DL"), s("U")));              // UC, DL, U
    best = max(best, add2(s("UC"), sv(4)));
    best = max(best, add2(s("UC"), sv(5)));
    best = max(best, add3(s("UCL"), s("D"), s("U")));              // UCL, D, U
    best = max(best, add2(s("UCL"), sv(0)));
    best = max(best, add4(s("UCC"), s("D"), s("U"), s("D")));      // UCC, D, U, D
    best = max(best, add3(s("UCC"), s("D"), sv(0)));
    return best;
}

Profile leaf() {
    Profile p;
    p.t = 1;
    p.v[index_of("")] = p.v[index_of("DC")] = 1;
    p.v[index_of("D")] = p.v[index_of("D_")] = -4;
    p.normalize();
    return p;
}

Profile merge_at_root(const Profile &x, const Profile &y) {
    Profile z;
    z.t = x.t * (1 - y.t);
    int bonus = 5 * x.t * y.t;
    for (auto [k, i, j] : single_rules) {
        if (x.v[i] == missing || y.v[j] == missing) continue;
        z.v[k] = max(z.v[k], x.v[i] + y.v[j] + bonus);
    }
    for (auto [k, a, b, c, d] : double_rules) {
        int left = x.total(a, b), right = y.total(c, d);
        if (left == missing || right == missing) continue;
        int bound = left + right + 2 * bonus;
        if (k < S) bound = (bound + (bound > 0)) / 2;
        z.v[k] = max(z.v[k], bound);
    }
    z.normalize();
    return z;
}

inline bool weaker(const Profile &a, const Profile &b) {
    if (a.t != b.t) return false;
    for (int i = 0; i < N; ++i) if (a.v[i] > b.v[i]) return false;
    return true;
}

inline bool weaker_v(const Profile &a, const Profile &b) {
    for (int i = 0; i < N; ++i) if (a.v[i] > b.v[i]) return false;
    return true;
}

bool covers(const vector<Profile> &fam, const Profile &z) {
    for (const auto &p : fam) if (weaker(p, z)) return true;
    return false;
}

bool covers_v(const vector<Profile> &fam, const Profile &z) {
    for (const auto &p : fam) if (weaker_v(p, z)) return true;
    return false;
}

vector<Profile> find_tree_family() {
    struct Cand : Profile { int born; };
    vector<Cand> cur{{leaf(), 0}};
    for (int round = 0;; ++round) {
        auto next = cur;
        bool changed = false;
        for (auto &x : cur)
            for (auto &y : cur) {
                if (x.born != round && y.born != round) continue;
                auto z = merge_at_root(x, y);
                if (any_of(next.begin(), next.end(), [&](auto &p) { return weaker(p, z); }))
                    continue;
                erase_if(next, [&](auto &p) { return weaker(z, p); });
                next.push_back({z, round + 1});
                changed = true;
            }
        if (!changed) return {cur.begin(), cur.end()};
        cur.swap(next);
    }
}

Profile drop_full(const Profile &p) {
    Profile q;
    q.t = p.t;
    for (int i = 0; i < W; ++i)
        if (p.v[2 * i + 1] != missing) q.v[2 * i] = q.v[2 * i + 1] = p.v[2 * i + 1];
    assert(saved[5].first == "U_" && saved[5].second == "DL_");
    if (p.v[S + 5] != missing) q.v[S + 5] = p.v[S + 5];
    q.normalize();
    return q;
}

Profile lift_B(const Profile &tb, int delta) {
    Profile q;
    q.t = tb.t - delta;
    for (int i = 0; i < W; ++i) {
        if (tb.v[2 * i + 1] != missing) {
            q.v[2 * i + 1] = tb.v[2 * i + 1] + 5 * delta;
            q.v[2 * i] = max(q.v[2 * i], q.v[2 * i + 1]);
        }
        if (tb.v[2 * i] != missing)
            q.v[2 * i] = max(q.v[2 * i], tb.v[2 * i] - 10 + 5 * delta);
    }
    for (int k = S; k < N; ++k) {
        if (tb.v[k] == missing) continue;
        auto [a, b] = slots[k - S];
        int loss = ((a % 2 == 0) ? 10 : 0) + ((b % 2 == 0) ? 10 : 0);
        q.v[k] = max(q.v[k], tb.v[k] - loss + 10 * delta);
    }
    q.normalize();
    return q;
}

Profile shift_v(const Profile &p, int delta) {
    if (delta == 0) return p;
    Profile q;
    q.t = p.t;
    for (int i = 0; i < N; ++i) {
        int scale = i < S ? 1 : 2;
        if (p.v[i] != missing) q.v[i] = p.v[i] + 5 * delta * scale;
    }
    q.normalize();
    return q;
}

Profile max_v(const Profile &a, const Profile &b, int t_out) {
    Profile z;
    z.t = t_out;
    for (int i = 0; i < N; ++i) z.v[i] = max(a.v[i], b.v[i]);
    z.normalize();
    return z;
}

void add_ac(vector<Profile> &vec, const Profile &p) {
    if (any_of(vec.begin(), vec.end(), [&](auto &q) { return weaker(q, p); })) return;
    erase_if(vec, [&](auto &q) { return weaker(p, q); });
    vec.push_back(p);
}

void add_ac_v(vector<Profile> &vec, const Profile &p) {
    if (any_of(vec.begin(), vec.end(), [&](auto &q) { return weaker_v(q, p); })) return;
    erase_if(vec, [&](auto &q) { return weaker_v(p, q); });
    vec.push_back(p);
}

vector<Profile> close_under_stems(const vector<Profile> &init,
                                  const vector<Profile> &trees) {
    struct Cand : Profile { int born; };
    vector<Cand> cur;
    for (auto &p : init) cur.push_back({p, 0});
    for (int round = 0;; ++round) {
        auto next = cur;
        bool changed = false;
        for (auto &u : cur) {
            if (u.born != round) continue;
            for (auto &tr : trees) {
                auto z = merge_at_root(tr, u);
                if (any_of(next.begin(), next.end(), [&](auto &q) { return weaker(q, z); }))
                    continue;
                erase_if(next, [&](auto &q) { return weaker(z, q); });
                next.push_back({z, round + 1});
                changed = true;
            }
        }
        cur.swap(next);
        if (!changed) return {cur.begin(), cur.end()};
    }
}

// Exact 2^n state-space check (for n <= 16) returning {alpha, m, max_8pattern_margin}.
tuple<int, int, int> verify_exact_graph(int n, const vector<pair<int, int>> &edges) {
    assert(n <= 16);
    vector<uint32_t> adj(n, 0);
    for (auto [u, v] : edges) {
        assert(0 <= u && u < n && 0 <= v && v < n && u != v);
        assert(((adj[u] >> v) & 1U) == 0U);
        adj[u] |= 1U << v;
        adj[v] |= 1U << u;
    }
    // Connectivity check from root 0.
    uint32_t seen = 1U, qmask = 1U;
    while (qmask) {
        int u = __builtin_ctz(qmask);
        qmask &= qmask - 1;
        uint32_t add = adj[u] & ~seen;
        seen |= add;
        qmask |= add;
    }
    assert(seen == (1U << n) - 1U);

    const uint32_t total_states = 1U << n;
    vector<uint8_t> indep(total_states, 0);
    indep[0] = 1;
    int alpha = 0;
    for (uint32_t s = 1; s < total_states; ++s) {
        int v = __builtin_ctz(s);
        if (indep[s ^ (1U << v)] && (s & adj[v]) == 0) {
            indep[s] = 1;
            alpha = max(alpha, __builtin_popcount(s));
        }
    }

    vector<pair<uint32_t, uint32_t>> jumps;
    for (int b = 0; b < n; ++b)
        for (int a = 0; a < n; ++a)
            if ((adj[b] >> a) & 1U)
                for (int c = 0; c < n; ++c)
                    if (a != c && ((adj[b] >> c) & 1U))
                        jumps.push_back({(1U << a) | (1U << b), 1U << c});

    vector<int> nbr0;
    for (int y = 0; y < n; ++y)
        if ((adj[0] >> y) & 1U) nbr0.push_back(y);

    // 1. Exact 0-1 BFS for m(A, 0).
    vector<int> dist(total_states, 1000000);
    uint32_t full = total_states - 1U;
    dist[full] = 0;
    deque<uint32_t> dq{full};
    int best_m = 1000000;
    while (!dq.empty()) {
        uint32_t p = dq.front();
        dq.pop_front();
        int d = dist[p];
        if (d > best_m) break;
        if (indep[p]) best_m = min(best_m, d);
        if ((p & 1U) == 0U) {
            uint32_t q = p | 1U;
            if (dist[q] > d) {
                dist[q] = d;
                dq.push_front(q);
            }
        } else {
            int nd = d + 1;
            uint32_t qd = p ^ 1U;
            if (dist[qd] > nd) {
                dist[qd] = nd;
                dq.push_back(qd);
            }
            for (int y : nbr0) {
                uint32_t qul = p ^ 1U ^ (1U << y);
                if (dist[qul] > nd) {
                    dist[qul] = nd;
                    dq.push_back(qul);
                }
            }
        }
        int nd = d + 1;
        if (nd <= best_m) {
            for (auto [ab, cb] : jumps) {
                if ((p & ab) == ab && (p & cb) == 0U) {
                    uint32_t qj = (p ^ ab) | cb;
                    if (dist[qj] > nd) {
                        dist[qj] = nd;
                        dq.push_back(qj);
                    }
                }
            }
        }
    }

    // 2. Exact word-by-word reachable terminal sizes for SmallFans.md's 8 cyclic patterns.
    auto close_jumps = [&](const vector<uint8_t> &start) {
        vector<uint8_t> vis = start;
        vector<uint32_t> stack;
        for (uint32_t s = 0; s < total_states; ++s)
            if (vis[s]) stack.push_back(s);
        while (!stack.empty()) {
            uint32_t p = stack.back();
            stack.pop_back();
            for (auto [ab, cb] : jumps) {
                if ((p & ab) == ab && (p & cb) == 0U) {
                    uint32_t q = (p ^ ab) | cb;
                    if (!vis[q]) {
                        vis[q] = 1;
                        stack.push_back(q);
                    }
                }
            }
        }
        return vis;
    };

    map<string, vector<uint8_t>> reach_cache;
    vector<uint8_t> init_set(total_states, 0);
    init_set[full] = 1;
    reach_cache[""] = close_jumps(init_set);

    auto get_reach = [&](auto &&self, const string &w) -> const vector<uint8_t> & {
        auto it = reach_cache.find(w);
        if (it != reach_cache.end()) return it->second;
        const auto &prev = self(self, w.substr(0, w.size() - 1));
        char op = w.back();
        vector<uint8_t> step_set(total_states, 0);
        for (uint32_t s = 0; s < total_states; ++s) {
            if (!prev[s]) continue;
            if (op == 'C') {
                if ((s & 1U) == 0U) step_set[s | 1U] = 1;
            } else if (op == 'D') {
                if (s & 1U) step_set[s ^ 1U] = 1;
            } else if (op == 'U') {
                if (s & 1U)
                    for (int y : nbr0)
                        if ((s >> y) & 1U) step_set[s ^ 1U ^ (1U << y)] = 1;
            } else if (op == 'L') {
                if (s & 1U)
                    for (int y : nbr0)
                        if (((s >> y) & 1U) == 0U) step_set[s ^ 1U ^ (1U << y)] = 1;
            }
        }
        reach_cache[w] = close_jumps(step_set);
        return reach_cache[w];
    };

    auto best_f = [&](const string &w) {
        const auto &vis = get_reach(get_reach, w);
        int max_g = -1;
        for (uint32_t s = 0; s < total_states; ++s)
            if (vis[s] && indep[s]) max_g = max(max_g, __builtin_popcount(s));
        return max_g < 0 ? missing : n + 5 * (max_g - alpha);
    };

    const vector<vector<string>> patterns = {
        {"UL"},
        {"UC", "D"},
        {"UCU", "DL"},
        {"UCUC", "D", "D"},
        {"UCD", "DC", "U"},
        {"UC", "DL", "U"},
        {"UCL", "D", "U"},
        {"UCC", "D", "U", "D"},
    };
    int max_pat = missing;
    for (const auto &pat : patterns) {
        int sum = 0;
        bool ok = true;
        for (const auto &w : pat) {
            int fw = best_f(w);
            if (fw == missing) { ok = false; break; }
            sum += fw;
        }
        if (ok) max_pat = max(max_pat, sum);
    }
    return {alpha, best_m, max_pat};
}

} // namespace

[[maybe_unused]] int check_unicyclic_sharp(vector<Profile> &trees, vector<Profile> &unicyclic) {
    build_rules();
    trees = find_tree_family();
    int T = static_cast<int>(trees.size());
    if (T != 270) return 1;
    const Profile &P1 = trees[0];
    const Profile &P2 = trees[1];
    if (!weaker(P1, leaf()) || !weaker(leaf(), P1)) return 1;
    if (P1.v[index_of("")] != 1) return 1;
    for (int i = 1; i < T; ++i)
        if (trees[i].v[index_of("")] != missing) return 1;
    auto P2_check = merge_at_root(P1, P1);
    if (!weaker(P2, P2_check) || !weaker(P2_check, P2) || P2.t != 0) return 1;

    // 1. Certify T_270 and check SmallFans 8 cyclic patterns on T_270 \ {leaf}.
    if (!covers(trees, leaf())) return 1;
    for (auto &x : trees) {
        if (!x.good1()) return 1;
        for (auto &y : trees)
            if (!covers(trees, merge_at_root(x, y))) return 1;
    }
    int tree_min8 = 999;
    for (int i = 1; i < T; ++i) {
        int b8 = best_8pattern(trees[i]);
        if (b8 < 1) return 1;
        tree_min8 = min(tree_min8, b8);
    }

    // 2. Build intermediate covering antichains.
    vector<vector<Profile>> Q_set(T);
    for (int i1 = 0; i1 < T; ++i1)
        for (int ir = 0; ir < T; ++ir)
            add_ac(Q_set[i1], merge_at_root(trees[i1], trees[ir]));

    vector<Profile> df_of(T);
    for (int i = 0; i < T; ++i) df_of[i] = drop_full(trees[i]);

    vector<Profile> L_set;
    for (int i0 = 0; i0 < T; ++i0)
        for (int i1 = 0; i1 < T; ++i1)
            add_ac(L_set, merge_at_root(trees[i0], df_of[i1]));

    vector<vector<int>> L_cover_id(T, vector<int>(T, -1));
    for (int i0 = 0; i0 < T; ++i0) {
        for (int i1 = 0; i1 < T; ++i1) {
            auto l_ex = merge_at_root(trees[i0], df_of[i1]);
            for (size_t k = 0; k < L_set.size(); ++k)
                if (weaker(L_set[k], l_ex)) {
                    L_cover_id[i0][i1] = static_cast<int>(k);
                    break;
                }
            if (L_cover_id[i0][i1] < 0) return 1;
        }
    }

    vector<vector<Profile>> PA_tR0(L_set.size()), PA_tR1(L_set.size()), PA_all(L_set.size());
    for (size_t lid = 0; lid < L_set.size(); ++lid) {
        for (int ir = 0; ir < T; ++ir) {
            auto z = merge_at_root(L_set[lid], trees[ir]);
            add_ac_v(PA_all[lid], z);
            if (trees[ir].t == 0) add_ac_v(PA_tR0[lid], z);
            else add_ac_v(PA_tR1[lid], z);
        }
    }

    // Build U_init covering all non-square-branch unicyclic graphs (bare C_4 at r=0 checked directly).
    vector<Profile> U_init;

    // Case 0: bare C_3.
    auto c3_pure = max_v(
        shift_v(merge_at_root(merge_at_root(P1, df_of[0]), P1), 1),
        lift_B(merge_at_root(P1, merge_at_root(P1, P1)), 1), 0);
    add_ac(U_init, c3_pure);

    // Case IIa: bare C_4 (r=0 directly checked; r=1, S_0=leaf is the 5-vertex square branch).
    auto L00 = merge_at_root(P1, df_of[0]);
    auto P4 = merge_at_root(P1, merge_at_root(P1, P2));
    auto C4 = max_v(merge_at_root(L00, P2), lift_B(P4, 0), 0);
    if (!C4.good1_single()) return 1;
    int c4_min8 = best_8pattern(C4);
    if (c4_min8 < 1) return 1;
    auto sqfan5 = merge_at_root(P1, C4);
    for (int it = 1; it < T; ++it) add_ac(U_init, merge_at_root(trees[it], C4));
    for (int it = 0; it < T; ++it) add_ac(U_init, merge_at_root(trees[it], sqfan5));

    // Case IIb: l=4, c0=c1=c3=0, c2 in 1..269 (delta_B = 0, t_{B_0} = 0 always).
    for (int i2 = 1; i2 < T; ++i2) {
        auto pa = merge_at_root(L00, merge_at_root(P1, trees[i2]));
        auto tb = merge_at_root(P1, merge_at_root(P1, merge_at_root(trees[i2], P1)));
        if (tb.t != 0) return 1;
        add_ac(U_init, max_v(pa, lift_B(tb, 0), 0));
    }

    // Case IIc: l>=5, c0=c1=c_{l-1}=0.
    vector<Profile> N_c2c;
    for (int ir3 = 0; ir3 < T; ++ir3) add_ac(N_c2c, merge_at_root(P1, trees[ir3]));

    vector<Profile> PA_c2c_tR0;
    for (int ir = 1; ir < T; ++ir) {
        auto R = merge_at_root(P1, trees[ir]);
        if (R.t == 0) add_ac_v(PA_c2c_tR0, merge_at_root(L00, R));
    }
    for (int i3 = 0; i3 < T; ++i3) {
        auto me = merge_at_root(P1, merge_at_root(P1, merge_at_root(P1, df_of[i3])));
        vector<Profile> PE_i3, PB_e_d0t0;
        for (auto &n : N_c2c) add_ac_v(PE_i3, merge_at_root(me, n));
        for (int iq4 = 1; iq4 < T; ++iq4) {
            auto tb = merge_at_root(P1, merge_at_root(P1, merge_at_root(P1, merge_at_root(trees[i3], trees[iq4]))));
            auto d0 = lift_B(tb, 0);
            if (d0.t == 0) add_ac(PB_e_d0t0, d0);
        }
        for (auto &pe : PE_i3)
            for (auto &pb : PB_e_d0t0)
                add_ac(U_init, max_v(pe, pb, 0));
    }
    vector<Profile> PB_c2c_d0t1;
    for (int i2 = 0; i2 < T; ++i2) {
        auto m = merge_at_root(P1, merge_at_root(P1, df_of[i2]));
        vector<Profile> PD_i2, PB_d0t0, PB_d1t0;
        for (auto &n : N_c2c) add_ac_v(PD_i2, merge_at_root(m, n));
        for (int iq = 1; iq < T; ++iq) {
            auto tb = merge_at_root(P1, merge_at_root(P1, merge_at_root(trees[i2], trees[iq])));
            auto d0 = lift_B(tb, 0);
            if (d0.t == 0) { if (i2 >= 1) add_ac(PB_d0t0, d0); }
            else add_ac(PB_c2c_d0t1, d0);
            if (tb.t == 1) add_ac(PB_d1t0, lift_B(tb, 1));
        }
        for (auto &pd : PD_i2) {
            for (auto &pb : PB_d0t0) add_ac(U_init, max_v(pd, pb, 0));
            for (auto &pb : PB_d1t0) add_ac(U_init, max_v(pd, pb, 0));
        }
    }
    for (auto &pa : PA_c2c_tR0)
        for (auto &pb : PB_c2c_d0t1)
            add_ac(U_init, max_v(pa, pb, 1));

    // Case Ia: (c0, c1) != (0, 0), excluding (c0=0, c1=1, d0t1).
    for (int i0 = 0; i0 < T; ++i0) {
        for (int i1 = 0; i1 < T; ++i1) {
            if (i0 == 0 && i1 == 0) continue;
            int lid = L_cover_id[i0][i1];
            vector<Profile> PBs_d0_t0, PBs_d0_t1, PBs_d1_t0;
            for (auto &q : Q_set[i1]) {
                auto tb = merge_at_root(trees[i0], q);
                auto d0 = lift_B(tb, 0);
                if (d0.t == 0) add_ac(PBs_d0_t0, d0);
                else add_ac(PBs_d0_t1, d0);
                if (tb.t == 1) add_ac(PBs_d1_t0, lift_B(tb, 1));
            }
            for (auto &pa : PA_all[lid])
                for (auto &pb : PBs_d0_t0)
                    add_ac(U_init, max_v(pa, pb, 0));
            if (!(i0 == 0 && i1 == 1)) {
                for (auto &pa : PA_tR0[lid])
                    for (auto &pb : PBs_d0_t1)
                        add_ac(U_init, max_v(pa, pb, 1));
            }
            int dA = (trees[i0].t == 1 && trees[i1].t == 1) ? 1 : 0;
            const auto &pa_d1 = (trees[i0].t == 1 && trees[i1].t == 1) ? PA_tR1[lid] : PA_all[lid];
            for (auto &pa : pa_d1) {
                auto pas = shift_v(pa, dA);
                for (auto &pb : PBs_d1_t0)
                    add_ac(U_init, max_v(pas, pb, 0));
            }
        }
    }

    // Case Ib: c0=0, c1=1, c_{l-1} in {0, 1}, d0t1.
    auto L01 = merge_at_root(P1, df_of[1]);
    auto ib_l3_pb = lift_B(merge_at_root(P1, merge_at_root(P2, P2)), 0);
    if (ib_l3_pb.t != 1) return 1;
    auto ib_l3 = max_v(
        max_v(merge_at_root(L01, P2), ib_l3_pb, 1),
        merge_at_root(P1, merge_at_root(P2, df_of[1])), 1);
    add_ac(U_init, ib_l3);

    for (int i3 : {0, 1}) {
        for (int i2 = 0; i2 < T; ++i2) {
            if (i3 == 0 && trees[i2].t == 0) continue;
            auto pa = merge_at_root(L01, merge_at_root(trees[i3], trees[i2]));
            auto pb = lift_B(merge_at_root(P1, merge_at_root(P2, merge_at_root(trees[i2], trees[i3]))), 0);
            if (pb.t != 1) return 1;
            auto pbz = merge_at_root(P1, merge_at_root(P2, merge_at_root(trees[i2], df_of[i3])));
            add_ac(U_init, max_v(max_v(pa, pb, 1), pbz, 1));
        }
    }

    vector<Profile> PA_ib5, N_ib5, PDPB_ib5;
    for (int iL : {0, 1})
        for (int ir = 1; ir < T; ++ir) {
            auto R = merge_at_root(trees[iL], trees[ir]);
            if (R.t == 0) add_ac_v(PA_ib5, merge_at_root(L01, R));
        }
    for (int iL : {0, 1})
        for (int ir3 = 0; ir3 < T; ++ir3)
            add_ac(N_ib5, merge_at_root(trees[iL], trees[ir3]));
    for (int i2 = 0; i2 < T; ++i2) {
        auto m = merge_at_root(P1, merge_at_root(P2, df_of[i2]));
        vector<Profile> PD_i2, PB_i2;
        for (auto &n : N_ib5) add_ac_v(PD_i2, merge_at_root(m, n));
        for (int iq = 1; iq < T; ++iq) {
            auto tb = merge_at_root(P1, merge_at_root(P2, merge_at_root(trees[i2], trees[iq])));
            auto d0 = lift_B(tb, 0);
            if (d0.t == 1) add_ac(PB_i2, d0);
        }
        for (auto &pd : PD_i2)
            for (auto &pb : PB_i2)
                add_ac(PDPB_ib5, max_v(pd, pb, 1));
    }
    for (auto &pdpb : PDPB_ib5)
        for (auto &pa : PA_ib5)
            add_ac(U_init, max_v(pdpb, pa, 1));

    // 3. Close under arbitrary stems and run direct end-to-end verification.
    auto U = close_under_stems(U_init, trees);
    array<vector<Profile>, 2> U_by_t;
    for (auto &u : U) U_by_t[u.t].push_back(u);

    int uni_min8 = 999;
    for (auto &u : U) {
        if (!u.good1_single()) return 1;
        int b8 = best_8pattern(u);
        if (b8 < 1) return 1;
        uni_min8 = min(uni_min8, b8);
    }

    for (int i1 = 0; i1 < T; ++i1)
        for (int ir = 0; ir < T; ++ir)
            if (!covers(Q_set[i1], merge_at_root(trees[i1], trees[ir]))) return 1;
    for (int i0 = 0; i0 < T; ++i0)
        for (int i1 = 0; i1 < T; ++i1)
            if (!weaker(L_set[L_cover_id[i0][i1]], merge_at_root(trees[i0], df_of[i1])))
                return 1;
    for (size_t lid = 0; lid < L_set.size(); ++lid) {
        for (int ir = 0; ir < T; ++ir) {
            auto z = merge_at_root(L_set[lid], trees[ir]);
            if (!covers_v(PA_all[lid], z)) return 1;
            if (trees[ir].t == 0 && !covers_v(PA_tR0[lid], z)) return 1;
            if (trees[ir].t == 1 && !covers_v(PA_tR1[lid], z)) return 1;
        }
    }
    for (int ir3 = 0; ir3 < T; ++ir3)
        if (!covers(N_c2c, merge_at_root(P1, trees[ir3]))) return 1;
    for (int ir = 1; ir < T; ++ir) {
        auto R = merge_at_root(P1, trees[ir]);
        if (R.t == 0 && !covers_v(PA_c2c_tR0, merge_at_root(L00, R))) return 1;
    }
    for (int iL : {0, 1})
        for (int ir = 1; ir < T; ++ir) {
            auto R = merge_at_root(trees[iL], trees[ir]);
            if (R.t == 0 && !covers_v(PA_ib5, merge_at_root(L01, R))) return 1;
        }
    for (int iL : {0, 1})
        for (int ir3 = 0; ir3 < T; ++ir3)
            if (!covers(N_ib5, merge_at_root(trees[iL], trees[ir3]))) return 1;

    size_t base_checks = 0;
    if (!covers(U_by_t[0], c3_pure)) return 1;
    base_checks++;
    for (int it = 1; it < T; ++it) {
        auto z = merge_at_root(trees[it], C4);
        if (!covers(U_by_t[z.t], z)) return 1;
        base_checks++;
    }
    for (int it = 0; it < T; ++it) {
        auto z = merge_at_root(trees[it], sqfan5);
        if (!covers(U_by_t[z.t], z)) return 1;
        base_checks++;
    }
    for (int i2 = 1; i2 < T; ++i2) {
        auto pa = merge_at_root(L00, merge_at_root(P1, trees[i2]));
        auto tb = merge_at_root(P1, merge_at_root(P1, merge_at_root(trees[i2], P1)));
        if (!covers(U_by_t[0], max_v(pa, lift_B(tb, 0), 0))) return 1;
        base_checks++;
    }
    for (int i3 = 0; i3 < T; ++i3) {
        auto me = merge_at_root(P1, merge_at_root(P1, merge_at_root(P1, df_of[i3])));
        vector<Profile> PE_i3, PB_e_d0t0;
        for (auto &n : N_c2c) add_ac_v(PE_i3, merge_at_root(me, n));
        for (auto &n : N_c2c)
            if (!covers_v(PE_i3, merge_at_root(me, n))) return 1;
        for (int iq4 = 1; iq4 < T; ++iq4) {
            auto tb = merge_at_root(P1, merge_at_root(P1, merge_at_root(P1, merge_at_root(trees[i3], trees[iq4]))));
            auto d0 = lift_B(tb, 0);
            if (d0.t == 0) add_ac(PB_e_d0t0, d0);
        }
        for (int iq4 = 1; iq4 < T; ++iq4) {
            auto tb = merge_at_root(P1, merge_at_root(P1, merge_at_root(P1, merge_at_root(trees[i3], trees[iq4]))));
            auto d0 = lift_B(tb, 0);
            if (d0.t == 0 && !covers(PB_e_d0t0, d0)) return 1;
        }
        for (auto &pe : PE_i3)
            for (auto &pb : PB_e_d0t0) {
                if (!covers(U_by_t[0], max_v(pe, pb, 0))) return 1;
                base_checks++;
            }
    }
    for (int i2 = 0; i2 < T; ++i2) {
        auto m = merge_at_root(P1, merge_at_root(P1, df_of[i2]));
        vector<Profile> PD_i2, PB_d0t0, PB_d1t0;
        for (auto &n : N_c2c) add_ac_v(PD_i2, merge_at_root(m, n));
        for (auto &n : N_c2c)
            if (!covers_v(PD_i2, merge_at_root(m, n))) return 1;
        for (int iq = 1; iq < T; ++iq) {
            auto tb = merge_at_root(P1, merge_at_root(P1, merge_at_root(trees[i2], trees[iq])));
            auto d0 = lift_B(tb, 0);
            if (d0.t == 0) { if (i2 >= 1) add_ac(PB_d0t0, d0); }
            else if (!covers(PB_c2c_d0t1, d0)) return 1;
            if (tb.t == 1) add_ac(PB_d1t0, lift_B(tb, 1));
        }
        for (int iq = 1; iq < T; ++iq) {
            auto tb = merge_at_root(P1, merge_at_root(P1, merge_at_root(trees[i2], trees[iq])));
            auto d0 = lift_B(tb, 0);
            if (d0.t == 0 && i2 >= 1 && !covers(PB_d0t0, d0)) return 1;
            if (tb.t == 1 && !covers(PB_d1t0, lift_B(tb, 1))) return 1;
        }
        for (auto &pd : PD_i2) {
            for (auto &pb : PB_d0t0) {
                if (!covers(U_by_t[0], max_v(pd, pb, 0))) return 1;
                base_checks++;
            }
            for (auto &pb : PB_d1t0) {
                if (!covers(U_by_t[0], max_v(pd, pb, 0))) return 1;
                base_checks++;
            }
        }
    }
    for (auto &pa : PA_c2c_tR0)
        for (auto &pb : PB_c2c_d0t1) {
            if (!covers(U_by_t[1], max_v(pa, pb, 1))) return 1;
            base_checks++;
        }
    for (int i0 = 0; i0 < T; ++i0) {
        for (int i1 = 0; i1 < T; ++i1) {
            if (i0 == 0 && i1 == 0) continue;
            int lid = L_cover_id[i0][i1];
            vector<Profile> PBs_d0_t0, PBs_d0_t1, PBs_d1_t0;
            for (auto &q : Q_set[i1]) {
                auto tb = merge_at_root(trees[i0], q);
                auto d0 = lift_B(tb, 0);
                if (d0.t == 0) add_ac(PBs_d0_t0, d0);
                else add_ac(PBs_d0_t1, d0);
                if (tb.t == 1) add_ac(PBs_d1_t0, lift_B(tb, 1));
            }
            for (auto &q : Q_set[i1]) {
                auto tb = merge_at_root(trees[i0], q);
                auto d0 = lift_B(tb, 0);
                if (d0.t == 0 && !covers(PBs_d0_t0, d0)) return 1;
                if (d0.t == 1 && !covers(PBs_d0_t1, d0)) return 1;
                if (tb.t == 1 && !covers(PBs_d1_t0, lift_B(tb, 1))) return 1;
            }
            for (auto &pa : PA_all[lid])
                for (auto &pb : PBs_d0_t0) {
                    if (!covers(U_by_t[0], max_v(pa, pb, 0))) return 1;
                    base_checks++;
                }
            if (!(i0 == 0 && i1 == 1)) {
                for (auto &pa : PA_tR0[lid])
                    for (auto &pb : PBs_d0_t1) {
                        if (!covers(U_by_t[1], max_v(pa, pb, 1))) return 1;
                        base_checks++;
                    }
            }
            int dA = (trees[i0].t == 1 && trees[i1].t == 1) ? 1 : 0;
            const auto &pa_d1 = (trees[i0].t == 1 && trees[i1].t == 1) ? PA_tR1[lid] : PA_all[lid];
            for (auto &pa : pa_d1) {
                auto pas = shift_v(pa, dA);
                for (auto &pb : PBs_d1_t0) {
                    if (!covers(U_by_t[0], max_v(pas, pb, 0))) return 1;
                    base_checks++;
                }
            }
        }
    }
    if (!covers(U_by_t[1], ib_l3)) return 1;
    base_checks++;
    for (int i3 : {0, 1})
        for (int i2 = 0; i2 < T; ++i2) {
            if (i3 == 0 && trees[i2].t == 0) continue;
            auto pa = merge_at_root(L01, merge_at_root(trees[i3], trees[i2]));
            auto pb = lift_B(merge_at_root(P1, merge_at_root(P2, merge_at_root(trees[i2], trees[i3]))), 0);
            auto pbz = merge_at_root(P1, merge_at_root(P2, merge_at_root(trees[i2], df_of[i3])));
            if (!covers(U_by_t[1], max_v(max_v(pa, pb, 1), pbz, 1))) return 1;
            base_checks++;
        }
    for (int i2 = 0; i2 < T; ++i2) {
        auto m = merge_at_root(P1, merge_at_root(P2, df_of[i2]));
        vector<Profile> PD_i2, PB_i2;
        for (auto &n : N_ib5) add_ac_v(PD_i2, merge_at_root(m, n));
        for (auto &n : N_ib5)
            if (!covers_v(PD_i2, merge_at_root(m, n))) return 1;
        for (int iq = 1; iq < T; ++iq) {
            auto tb = merge_at_root(P1, merge_at_root(P2, merge_at_root(trees[i2], trees[iq])));
            auto d0 = lift_B(tb, 0);
            if (d0.t == 1) add_ac(PB_i2, d0);
        }
        for (int iq = 1; iq < T; ++iq) {
            auto tb = merge_at_root(P1, merge_at_root(P2, merge_at_root(trees[i2], trees[iq])));
            auto d0 = lift_B(tb, 0);
            if (d0.t == 1 && !covers(PB_i2, d0)) return 1;
        }
        for (auto &pd : PD_i2)
            for (auto &pb : PB_i2)
                if (!covers(PDPB_ib5, max_v(pd, pb, 1))) return 1;
    }
    for (auto &pdpb : PDPB_ib5)
        for (auto &pa : PA_ib5) {
            if (!covers(U_by_t[1], max_v(pdpb, pa, 1))) return 1;
            base_checks++;
        }

    size_t stem_pairs = 0;
    for (auto &tr : trees)
        for (auto &u : U) {
            auto z = merge_at_root(tr, u);
            if (!covers(U_by_t[z.t], z)) return 1;
            stem_pairs++;
        }

    // 4. Certify the 5-vertex square branch and the 15-vertex bicyclic / tricyclic equality graphs.
    const vector<pair<int, int>> g_sq5 = {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 1}};
    const vector<pair<int, int>> g_bi15 = {
        {0, 1}, {1, 2}, {1, 3}, {3, 4},
        {4, 5}, {5, 6}, {6, 7}, {7, 8}, {8, 9}, {9, 6},
        {4, 10}, {10, 11}, {11, 12}, {12, 13}, {13, 14}, {14, 11}
    };
    const vector<pair<int, int>> g_tri15 = {
        {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 1},
        {3, 5}, {5, 6}, {6, 7}, {7, 8}, {8, 9}, {9, 6},
        {3, 10}, {10, 11}, {11, 12}, {12, 13}, {13, 14}, {14, 11}
    };
    auto [a5, m5, p5] = verify_exact_graph(5, g_sq5);
    auto [a15b, m15b, p15b] = verify_exact_graph(15, g_bi15);
    auto [a15t, m15t, p15t] = verify_exact_graph(15, g_tri15);
    if (a5 != 3 || m5 != 3 || p5 != 0) return 1;
    if (a15b != 9 || m15b != 9 || p15b != 0) return 1;
    if (a15t != 9 || m15t != 9 || p15t != 0) return 1;

    cout << "strict U_init=" << U_init.size()
         << " U_strict=" << U.size()
         << " base_checks=" << base_checks
         << " stem_pairs=" << stem_pairs << '\n';
    cout << "patterns8 trees=" << tree_min8
         << " bare_c4=" << c4_min8
         << " unicyclic=" << uni_min8 << '\n';
    cout << "equality_graphs sq5=(" << a5 << "," << m5 << "," << p5 << ")"
         << " bicyclic15=(" << a15b << "," << m15b << "," << p15b << ")"
         << " tricyclic15=(" << a15t << "," << m15t << "," << p15t << ")\n";
    unicyclic = std::move(U);
    unicyclic.push_back(C4);
    unicyclic.push_back(sqfan5);
    return 0;
}

#if !defined(CHECK_CACTUS_TWO) && !defined(CHECK_CACTUS_EARS)
int main() {
    vector<Profile> trees, unicyclic;
    return check_unicyclic_sharp(trees, unicyclic);
}
#endif
