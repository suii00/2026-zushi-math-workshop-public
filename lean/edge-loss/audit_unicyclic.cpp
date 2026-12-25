// Independent audit of the unicyclic equality classification, SmallFans 8-pattern
// extension, and unpruned exact 0-1 BFS enumeration of all rooted unicyclic graphs
// for 3 <= n <= 14 (657,196 graphs).

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace {
using namespace std;

// ---------- Part 1: Independent profile closure audit ----------
constexpr int W = 16, S = 2 * W, N = S + 6, missing = -1000;
const array<string, W> words = {
    "", "D", "U", "DC", "DD", "DL", "DU", "UC",
    "UD", "UL", "DLC", "UCC", "UCD", "UCL", "UCU", "UCUC"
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

void join(const string &a, const string &b, string c, int i, int j, set<Triple> &rules) {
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
        slots[k - S] = minmax(index_of(a), index_of(b));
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
            v[i] = v[i] < -16 * scale ? missing : min(v[i], 8 * scale);
        }
    }
    bool good1_single() const {
        for (int i = 0; i < W; ++i)
            if (v[2 * i] > fee[i]) return true;
        return false;
    }
    int sound_8pattern() const {
        auto s = [&](const string &w) { return v[index_of(w)]; };
        auto add2 = [](int a, int b) { return (a == missing || b == missing) ? missing : a + b; };
        auto add3 = [&](int a, int b, int c) { return add2(add2(a, b), c); };
        auto add4 = [&](int a, int b, int c, int d) { return add2(add3(a, b, c), d); };

        int best = missing;
        best = max(best, s("UL"));
        best = max(best, max(add2(s("UC"), s("D")), v[S + 1]));
        best = max(best, add2(s("UCU"), s("DL")));
        best = max(best, add3(s("UCUC"), s("D"), s("D")));
        best = max(best, add3(s("UCD"), s("DC"), s("U")));
        best = max(best, add3(s("UC"), s("DL"), s("U")));
        best = max(best, add2(s("UC"), v[S + 4]));
        best = max(best, add2(s("UC"), v[S + 5]));
        best = max(best, add3(s("UCL"), s("D"), s("U")));
        best = max(best, add2(s("UCL"), v[S + 0]));
        best = max(best, add4(s("UCC"), s("D"), s("U"), s("D")));
        best = max(best, add3(s("UCC"), s("D"), v[S + 0]));
        return best;
    }
};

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
bool covers(const vector<Profile> &s, const Profile &z) {
    for (const auto &p : s) if (weaker(p, z)) return true;
    return false;
}
void add_ac(vector<Profile> &ac, const Profile &z) {
    if (covers(ac, z)) return;
    erase_if(ac, [&](const auto &p) { return weaker(z, p); });
    ac.push_back(z);
}
void add_ac_v(vector<Profile> &ac, const Profile &z) {
    for (const auto &p : ac) if (weaker_v(p, z)) return;
    erase_if(ac, [&](const auto &p) { return weaker_v(z, p); });
    ac.push_back(z);
}

vector<Profile> find_tree_family() {
    struct Cand : Profile { int born; };
    vector<Cand> cur{{leaf(), 0}};
    for (int round = 0;; ++round) {
        auto nxt = cur;
        bool changed = false;
        for (auto &x : cur)
            for (auto &y : cur) {
                if (x.born != round && y.born != round) continue;
                auto z = merge_at_root(x, y);
                if (any_of(nxt.begin(), nxt.end(), [&](auto &p) { return weaker(p, z); }))
                    continue;
                erase_if(nxt, [&](auto &p) { return weaker(z, p); });
                nxt.push_back({z, round + 1});
                changed = true;
            }
        if (!changed) return {cur.begin(), cur.end()};
        cur.swap(nxt);
    }
}

Profile drop_full(const Profile &p) {
    Profile q;
    q.t = p.t;
    for (int i = 0; i < W; ++i)
        if (p.v[2 * i + 1] != missing) q.v[2 * i] = q.v[2 * i + 1] = p.v[2 * i + 1];
    for (int k = S; k < N; ++k) {
        auto [i, j] = slots[k - S];
        q.v[k] = ((i % 2 == 1) && (j % 2 == 1)) ? p.v[k] : missing;
    }
    q.normalize();
    return q;
}

Profile lift_B(const Profile &tb, int delta_B) {
    assert(tb.t >= delta_B);
    Profile q;
    q.t = tb.t - delta_B;
    for (int i = 0; i < W; ++i) {
        if (tb.v[2 * i + 1] != missing) {
            q.v[2 * i + 1] = tb.v[2 * i + 1] + 5 * delta_B;
            q.v[2 * i] = max(q.v[2 * i], q.v[2 * i + 1]);
        }
        if (tb.v[2 * i] != missing)
            q.v[2 * i] = max(q.v[2 * i], tb.v[2 * i] - 10 + 5 * delta_B);
    }
    for (int k = S; k < N; ++k) {
        if (tb.v[k] == missing) continue;
        auto [a, b] = slots[k - S];
        int loss = ((a % 2 == 0) ? 10 : 0) + ((b % 2 == 0) ? 10 : 0);
        q.v[k] = max(q.v[k], tb.v[k] - loss + 10 * delta_B);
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

// ---------- Part 2: Unpruned exact 0-1 BFS enumeration for 3 <= n <= 14 ----------
struct TreeNode {
    int sz;
    vector<int> ch;
};

vector<TreeNode> all_trees;
vector<vector<int>> trees_by_size;
uint64_t lo_at[6];

void init_enum(int max_sz) {
    for (int v = 0; v < 6; ++v) {
        uint64_t m = 0;
        for (int r = 0; r < 64; ++r)
            if ((r >> v) & 1) m |= (1ULL << r);
        lo_at[v] = m;
    }
    all_trees.clear();
    trees_by_size.assign(max_sz + 1, {});
    all_trees.push_back({1, {}});
    trees_by_size[1].push_back(0);
    for (int sz = 2; sz <= max_sz; ++sz) {
        vector<int> cur;
        auto dfs = [&](auto &&self, int rem, int min_id) -> void {
            if (rem == 0) {
                int id = static_cast<int>(all_trees.size());
                all_trees.push_back({sz, cur});
                trees_by_size[sz].push_back(id);
                return;
            }
            for (int csz = 1; csz <= rem; ++csz)
                for (int cid : trees_by_size[csz]) {
                    if (cid < min_id) continue;
                    cur.push_back(cid);
                    self(self, rem - csz, cid);
                    cur.pop_back();
                }
        };
        dfs(dfs, sz - 1, 0);
    }
}

struct Graph {
    int n, cycle_len, stem_len, cyc_u, cyc_v;
    vector<pair<int, int>> edges;
};

struct Trans {
    int hi_mask, hi_val, hi_xor;
    uint64_t lo_mask;
    int lo_delta;
};

struct SolverBuffers {
    vector<uint64_t> indep, visited, frontier, nxt;
    vector<Trans> pos_trans, neg_trans;
};

int compute_alpha_unicyclic(const Graph &g) {
    int n = g.n;
    vector<vector<int>> adj(n);
    for (auto [u, v] : g.edges) {
        if ((u == g.cyc_u && v == g.cyc_v) || (u == g.cyc_v && v == g.cyc_u)) continue;
        adj[u].push_back(v);
        adj[v].push_back(u);
    }
    vector<int> parent(n, -1), order{g.cyc_u};
    parent[g.cyc_u] = -2;
    for (size_t i = 0; i < order.size(); ++i) {
        int u = order[i];
        for (int v : adj[u])
            if (parent[v] == -1) {
                parent[v] = u;
                order.push_back(v);
            }
    }
    auto run_dp = [&](int forbid) {
        vector<int> dp0(n, 0), dp1(n, 1);
        for (int idx = n - 1; idx >= 0; --idx) {
            int u = order[idx];
            int s0 = 0, s1 = (u == forbid ? -1000000 : 1);
            for (int v : adj[u])
                if (parent[v] == u) {
                    s0 += max(dp0[v], dp1[v]);
                    s1 += dp0[v];
                }
            dp0[u] = s0;
            dp1[u] = s1;
        }
        return pair{dp0[g.cyc_u], dp1[g.cyc_u]};
    };
    return max(run_dp(-1).first, run_dp(g.cyc_v).second);
}

int solve_exact_m(const Graph &g, SolverBuffers &buf) {
    int n = g.n;
    int W64 = (n <= 6) ? 1 : (1 << (n - 6));
    uint64_t valid_lo = (n < 6) ? ((1ULL << (1 << n)) - 1ULL) : ~0ULL;
    buf.indep.assign(W64, valid_lo);
    vector<vector<int>> adj(n);
    for (auto [u, v] : g.edges) {
        adj[u].push_back(v);
        adj[v].push_back(u);
        int a = min(u, v), b = max(u, v);
        if (b < 6) {
            uint64_t bad = ~(lo_at[a] & lo_at[b]);
            for (int w = 0; w < W64; ++w) buf.indep[w] &= bad;
        } else if (a < 6) {
            int bit_b = 1 << (b - 6);
            uint64_t bad = ~lo_at[a];
            for (int w = bit_b; w < W64; w = (w + 1) | bit_b) buf.indep[w] &= bad;
        } else {
            int bits = (1 << (a - 6)) | (1 << (b - 6));
            for (int w = bits; w < W64; w = (w + 1) | bits) buf.indep[w] = 0;
        }
    }

    buf.pos_trans.clear();
    buf.neg_trans.clear();
    auto add_trans = [&](int a, int b, int c) {
        int hm = 0, hv = 0, hx = 0, ld = 0;
        uint64_t lm = valid_lo;
        auto add_rem = [&](int v) {
            if (v < 0) return;
            if (v < 6) { lm &= lo_at[v]; ld -= (1 << v); }
            else { int bit = 1 << (v - 6); hm |= bit; hv |= bit; hx |= bit; }
        };
        auto add_ins = [&](int v) {
            if (v < 0) return;
            if (v < 6) { lm &= ~lo_at[v]; ld += (1 << v); }
            else { int bit = 1 << (v - 6); hm |= bit; hx |= bit; }
        };
        add_rem(a);
        add_rem(b);
        add_ins(c);
        Trans tr{hm, hv, hx, lm, ld};
        if (ld >= 0) buf.pos_trans.push_back(tr);
        else buf.neg_trans.push_back(tr);
    };
    for (int b = 0; b < n; ++b)
        for (int a : adj[b])
            for (int c : adj[b])
                if (a != c) add_trans(a, b, c);
    add_trans(0, -1, -1);
    for (int y : adj[0]) {
        add_trans(0, y, -1);
        add_trans(0, -1, y);
    }

    buf.visited.assign(W64, 0);
    buf.frontier.assign(W64, 0);
    buf.nxt.assign(W64, 0);
    uint64_t init_bit = (n < 6) ? (1ULL << ((1 << n) - 1)) : (1ULL << 63);
    buf.visited[W64 - 1] = init_bit;
    buf.frontier[W64 - 1] = init_bit;
    uint64_t even_mask = 0x5555555555555555ULL & valid_lo;
    int all_w_mask = W64 - 1;

    for (int cost = 0; cost <= n; ++cost) {
        for (int w = 0; w < W64; ++w) {
            uint64_t f = buf.frontier[w];
            if (!f) continue;
            uint64_t add = ((f & even_mask) << 1) & ~buf.visited[w];
            if (add) {
                f |= add;
                buf.frontier[w] = f;
                buf.visited[w] |= add;
            }
            if (f & buf.indep[w]) return cost;
        }
        fill(buf.nxt.begin(), buf.nxt.end(), 0);
        for (const auto &t : buf.pos_trans) {
            int fm = all_w_mask ^ t.hi_mask;
            for (int s = fm;; s = (s - 1) & fm) {
                int w = t.hi_val | s;
                uint64_t x = buf.frontier[w] & t.lo_mask;
                if (x) buf.nxt[w ^ t.hi_xor] |= (x << t.lo_delta);
                if (s == 0) break;
            }
        }
        for (const auto &t : buf.neg_trans) {
            int fm = all_w_mask ^ t.hi_mask;
            int shift = -t.lo_delta;
            for (int s = fm;; s = (s - 1) & fm) {
                int w = t.hi_val | s;
                uint64_t x = buf.frontier[w] & t.lo_mask;
                if (x) buf.nxt[w ^ t.hi_xor] |= (x >> shift);
                if (s == 0) break;
            }
        }
        for (int w = 0; w < W64; ++w) {
            uint64_t nw = buf.nxt[w] & ~buf.visited[w];
            buf.visited[w] |= nw;
            buf.frontier[w] = nw;
        }
    }
    return -1;
}

Graph build_unicyclic(int n, const vector<int> &stem_ids, const vector<int> &cyc_ids) {
    Graph g{n, static_cast<int>(cyc_ids.size()) + 1, static_cast<int>(stem_ids.size()) - 1, 0, 0, {}};
    g.edges.reserve(n);
    int next_v = 0;
    auto attach = [&](auto &&self, int root_v, int tid) -> void {
        for (int cid : all_trees[tid].ch) {
            int cv = next_v++;
            g.edges.push_back({root_v, cv});
            self(self, cv, cid);
        }
    };
    int s = static_cast<int>(stem_ids.size());
    vector<int> stem_v(s);
    stem_v[s - 1] = next_v++;
    for (int i = s - 2; i >= 0; --i) {
        stem_v[i] = next_v++;
        g.edges.push_back({stem_v[i], stem_v[i + 1]});
    }
    int v0 = stem_v[0];
    int k = static_cast<int>(cyc_ids.size());
    vector<int> cyc_v(k);
    for (int i = 0; i < k; ++i) cyc_v[i] = next_v++;
    g.edges.push_back({v0, cyc_v[0]});
    for (int i = 0; i + 1 < k; ++i) g.edges.push_back({cyc_v[i], cyc_v[i + 1]});
    g.edges.push_back({cyc_v[k - 1], v0});
    g.cyc_u = v0;
    g.cyc_v = cyc_v[k - 1];
    for (int i = 0; i < s; ++i) attach(attach, stem_v[i], stem_ids[i]);
    for (int i = 0; i < k; ++i) attach(attach, cyc_v[i], cyc_ids[i]);
    return g;
}

} // namespace

int main() {
    // 1. Independent scratch audit of U_strict (3,505 profiles) and 8-pattern inequality.
    build_rules();
    const auto trees = find_tree_family();
    const int T = static_cast<int>(trees.size());
    if (T != 270) return 1;
    const Profile &L1 = trees[0];
    const Profile &T2_prof = trees[1];
    for (int i = 1; i < T; ++i)
        if (trees[i].sound_8pattern() < 1) return 1;

    vector<Profile> df(T);
    for (int i = 0; i < T; ++i) df[i] = drop_full(trees[i]);

    vector<vector<Profile>> Q_set(T);
    for (int i1 = 0; i1 < T; ++i1)
        for (int ir = 0; ir < T; ++ir)
            add_ac(Q_set[i1], merge_at_root(trees[i1], trees[ir]));

    vector<Profile> L_set;
    for (int i0 = 0; i0 < T; ++i0)
        for (int i1 = 0; i1 < T; ++i1)
            add_ac(L_set, merge_at_root(trees[i0], df[i1]));

    vector<vector<int>> l_id(T, vector<int>(T, -1));
    for (int i0 = 0; i0 < T; ++i0)
        for (int i1 = 0; i1 < T; ++i1) {
            Profile ex = merge_at_root(trees[i0], df[i1]);
            for (size_t k = 0; k < L_set.size(); ++k)
                if (weaker(L_set[k], ex)) { l_id[i0][i1] = static_cast<int>(k); break; }
            if (l_id[i0][i1] < 0) return 1;
        }

    vector<vector<Profile>> PA_all(L_set.size()), PA_tR0(L_set.size()), PA_tR1(L_set.size());
    for (size_t l = 0; l < L_set.size(); ++l)
        for (int ir = 0; ir < T; ++ir) {
            Profile z = merge_at_root(L_set[l], trees[ir]);
            add_ac_v(PA_all[l], z);
            if (trees[ir].t == 0) add_ac_v(PA_tR0[l], z);
            else add_ac_v(PA_tR1[l], z);
        }

    vector<Profile> U_init;
    Profile L00 = merge_at_root(L1, df[0]);
    add_ac(U_init, max_v(shift_v(merge_at_root(L00, L1), 1),
                         lift_B(merge_at_root(L1, merge_at_root(L1, L1)), 1), 0));

    Profile C4 = max_v(merge_at_root(L00, T2_prof),
                       lift_B(merge_at_root(L1, merge_at_root(L1, T2_prof)), 0), 0);
    if (!C4.good1_single() || C4.sound_8pattern() < 1) return 1;
    Profile sqfan5 = merge_at_root(L1, C4);
    for (int it = 1; it < T; ++it) add_ac(U_init, merge_at_root(trees[it], C4));
    for (int it = 0; it < T; ++it) add_ac(U_init, merge_at_root(trees[it], sqfan5));

    for (int i2 = 1; i2 < T; ++i2) {
        Profile pa = merge_at_root(L00, merge_at_root(L1, trees[i2]));
        Profile tb = merge_at_root(L1, merge_at_root(L1, merge_at_root(trees[i2], L1)));
        add_ac(U_init, max_v(pa, lift_B(tb, 0), 0));
    }

    vector<Profile> right_c2c, PA_c2c_tR0;
    for (int ir3 = 0; ir3 < T; ++ir3) add_ac(right_c2c, merge_at_root(L1, trees[ir3]));
    for (int ir = 1; ir < T; ++ir) {
        Profile R = merge_at_root(L1, trees[ir]);
        if (R.t == 0) add_ac_v(PA_c2c_tR0, merge_at_root(L00, R));
    }
    for (int i3 = 0; i3 < T; ++i3) {
        Profile left_e = merge_at_root(L1, merge_at_root(L1, merge_at_root(L1, df[i3])));
        vector<Profile> PE_i3, PB_e_d0t0;
        for (const auto &rn : right_c2c) add_ac_v(PE_i3, merge_at_root(left_e, rn));
        for (int iq4 = 1; iq4 < T; ++iq4) {
            Profile tb = merge_at_root(L1, merge_at_root(L1, merge_at_root(L1, merge_at_root(trees[i3], trees[iq4]))));
            Profile d0 = lift_B(tb, 0);
            if (d0.t == 0) add_ac(PB_e_d0t0, d0);
        }
        for (const auto &pe : PE_i3)
            for (const auto &pb : PB_e_d0t0)
                add_ac(U_init, max_v(pe, pb, 0));
    }
    vector<Profile> PB_c2c_d0t1;
    for (int i2 = 0; i2 < T; ++i2) {
        Profile left_d = merge_at_root(L1, merge_at_root(L1, df[i2]));
        vector<Profile> PD_i2, PB_d0t0, PB_d1t0;
        for (const auto &rn : right_c2c) add_ac_v(PD_i2, merge_at_root(left_d, rn));
        for (int iq = 1; iq < T; ++iq) {
            Profile tb = merge_at_root(L1, merge_at_root(L1, merge_at_root(trees[i2], trees[iq])));
            Profile d0 = lift_B(tb, 0);
            if (d0.t == 0) { if (i2 >= 1) add_ac(PB_d0t0, d0); }
            else add_ac(PB_c2c_d0t1, d0);
            if (tb.t == 1) add_ac(PB_d1t0, lift_B(tb, 1));
        }
        for (const auto &pd : PD_i2) {
            for (const auto &pb : PB_d0t0) add_ac(U_init, max_v(pd, pb, 0));
            for (const auto &pb : PB_d1t0) add_ac(U_init, max_v(pd, pb, 0));
        }
    }
    for (const auto &pa : PA_c2c_tR0)
        for (const auto &pb : PB_c2c_d0t1)
            add_ac(U_init, max_v(pa, pb, 1));

    for (int i0 = 0; i0 < T; ++i0) {
        for (int i1 = 0; i1 < T; ++i1) {
            if (i0 == 0 && i1 == 0) continue;
            int lid = l_id[i0][i1];
            vector<Profile> pb_00, pb_01, pb_10;
            for (const auto &q : Q_set[i1]) {
                Profile tb = merge_at_root(trees[i0], q);
                Profile d0 = lift_B(tb, 0);
                if (d0.t == 0) add_ac(pb_00, d0);
                else add_ac(pb_01, d0);
                if (tb.t == 1) add_ac(pb_10, lift_B(tb, 1));
            }
            for (const auto &pa : PA_all[lid])
                for (const auto &pb : pb_00)
                    add_ac(U_init, max_v(pa, pb, 0));
            if (!(i0 == 0 && i1 == 1))
                for (const auto &pa : PA_tR0[lid])
                    for (const auto &pb : pb_01)
                        add_ac(U_init, max_v(pa, pb, 1));
            bool bt1 = (trees[i0].t == 1 && trees[i1].t == 1);
            const auto &pa_src = bt1 ? PA_tR1[lid] : PA_all[lid];
            for (const auto &pa : pa_src) {
                Profile pas = shift_v(pa, bt1 ? 1 : 0);
                for (const auto &pb : pb_10)
                    add_ac(U_init, max_v(pas, pb, 0));
            }
        }
    }

    Profile L01 = merge_at_root(L1, df[1]);
    add_ac(U_init, max_v(max_v(merge_at_root(L01, T2_prof),
                               lift_B(merge_at_root(L1, merge_at_root(T2_prof, T2_prof)), 0), 1),
                         merge_at_root(L1, merge_at_root(T2_prof, df[1])), 1));
    for (int i3 : {0, 1})
        for (int i2 = 0; i2 < T; ++i2) {
            if (i3 == 0 && trees[i2].t == 0) continue;
            Profile pa = merge_at_root(L01, merge_at_root(trees[i3], trees[i2]));
            Profile pb = lift_B(merge_at_root(L1, merge_at_root(T2_prof, merge_at_root(trees[i2], trees[i3]))), 0);
            Profile pbz = merge_at_root(L1, merge_at_root(T2_prof, merge_at_root(trees[i2], df[i3])));
            add_ac(U_init, max_v(max_v(pa, pb, 1), pbz, 1));
        }

    vector<Profile> PA_ib5, right_ib5, PDPB_ib5;
    for (int iL : {0, 1}) {
        for (int ir = 1; ir < T; ++ir) {
            Profile R = merge_at_root(trees[iL], trees[ir]);
            if (R.t == 0) add_ac_v(PA_ib5, merge_at_root(L01, R));
        }
        for (int ir3 = 0; ir3 < T; ++ir3)
            add_ac(right_ib5, merge_at_root(trees[iL], trees[ir3]));
    }
    for (int i2 = 0; i2 < T; ++i2) {
        Profile left_d = merge_at_root(L1, merge_at_root(T2_prof, df[i2]));
        vector<Profile> PD_i2, PB_i2;
        for (const auto &rn : right_ib5) add_ac_v(PD_i2, merge_at_root(left_d, rn));
        for (int iq = 1; iq < T; ++iq) {
            Profile d0 = lift_B(merge_at_root(L1, merge_at_root(T2_prof, merge_at_root(trees[i2], trees[iq]))), 0);
            if (d0.t == 1) add_ac(PB_i2, d0);
        }
        for (const auto &pd : PD_i2)
            for (const auto &pb : PB_i2)
                add_ac(PDPB_ib5, max_v(pd, pb, 1));
    }
    for (const auto &pdpb : PDPB_ib5)
        for (const auto &pa : PA_ib5)
            add_ac(U_init, max_v(pdpb, pa, 1));

    struct CandU : Profile { int born; };
    vector<CandU> cur;
    for (const auto &p : U_init) cur.push_back({p, 0});
    for (int round = 0;; ++round) {
        auto nxt = cur;
        bool changed = false;
        for (const auto &u : cur) {
            if (u.born != round) continue;
            for (const auto &tr : trees) {
                Profile z = merge_at_root(tr, u);
                if (any_of(nxt.begin(), nxt.end(), [&](const auto &q) { return weaker(q, z); }))
                    continue;
                erase_if(nxt, [&](const auto &q) { return weaker(z, q); });
                nxt.push_back({z, round + 1});
                changed = true;
            }
        }
        if (!changed) break;
        cur.swap(nxt);
    }
    for (const auto &u : cur) {
        if (!u.good1_single()) return 1;
        if (u.sound_8pattern() < 1) return 1;
    }

    // 2. Unpruned exact 0-1 BFS enumeration of all 657,196 rooted unicyclic graphs (3 <= n <= 14).
    init_enum(12);
    const array<uint64_t, 15> expected_counts = {
        0, 0, 0, 1, 4, 15, 50, 164, 520, 1633, 5061, 15587, 47693, 145328, 441140
    };
    SolverBuffers buf;
    uint64_t grand_total = 0, eq_count = 0;
    for (int n = 3; n <= 14; ++n) {
        uint64_t cnt_n = 0;
        for (int cyc_len = 3; cyc_len <= n; ++cyc_len) {
            int cyc_k = cyc_len - 1;
            int max_stem = n - cyc_k;
            for (int stem_sz = 1; stem_sz <= max_stem; ++stem_sz) {
                vector<int> cur_stem, cyc_ids;
                auto gen_cyc = [&](auto &&self, int pos, int rem) -> void {
                    int left = cyc_k - pos;
                    if (left == 0) {
                        if (rem != 0) return;
                        for (int i = 0, j = cyc_k - 1; i < j; ++i, --j) {
                            if (cyc_ids[i] < cyc_ids[j]) break;
                            if (cyc_ids[i] > cyc_ids[j]) return;
                        }
                        ++cnt_n;
                        Graph g = build_unicyclic(n, cur_stem, cyc_ids);
                        int alpha = compute_alpha_unicyclic(g);
                        int m = solve_exact_m(g, buf);
                        int slack = n - 5 * (m + alpha - n);
                        assert(slack >= 0);
                        if (slack == 0) {
                            assert(n == 5 && cyc_len == 4 && g.stem_len == 1);
                            ++eq_count;
                        }
                        return;
                    }
                    int max_sz = rem - (left - 1);
                    for (int sz = 1; sz <= max_sz; ++sz)
                        for (int tid : trees_by_size[sz]) {
                            cyc_ids.push_back(tid);
                            self(self, pos + 1, rem - sz);
                            cyc_ids.pop_back();
                        }
                };
                auto gen_stem = [&](auto &&self, int rem) -> void {
                    if (rem == 0) {
                        cyc_ids.clear();
                        gen_cyc(gen_cyc, 0, n - stem_sz);
                        return;
                    }
                    for (int sz = 1; sz <= rem; ++sz)
                        for (int tid : trees_by_size[sz]) {
                            cur_stem.push_back(tid);
                            self(self, rem - sz);
                            cur_stem.pop_back();
                        }
                };
                gen_stem(gen_stem, stem_sz);
            }
        }
        if (cnt_n != expected_counts[n]) return 1;
        grand_total += cnt_n;
    }
    if (eq_count != 1) return 1;

    cout << "audit U_init=" << U_init.size()
         << " U_strict=" << cur.size()
         << " enumerated_3_to_14=" << grand_total
         << " equality_hits=" << eq_count << '\n';
    return 0;
}
