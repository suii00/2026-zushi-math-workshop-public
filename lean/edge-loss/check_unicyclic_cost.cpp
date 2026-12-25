// Independent verification of unicyclic single-component cost bounds for Problem 13.
// Verifies:
//   - L1/L2 (root on cycle with deg>=3, and deg=2 except Profiles 49 & 113)
//   - L3/L4 (C4 closure and n0<=8 deg(c0)=2 core closures + C5,C7..C12)
//   - R3-3 (covers(T270, p_empL) soundness and 165 shifted t=1 closure)
//   - Case I complete (x in V(C), all k>=3: 5d <= n, and <= n-1 for k>=5 or deg>=3)
//   - k=3 complete (Case I + Case II: 5d <= n-2 via unpruned closure)
//   - k=4,5 complete (Case I + Case II: 5d <= n via strict 4-tier closure)
//   - Case B complete (k>=4 Case II with both cycle neighbors of c0 in B4={239,250,264,265})
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <deque>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {

using namespace std;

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
    bool empty_root = !s.empty() && s.back() == '_';
    if (empty_root) s.pop_back();
    auto it = find(words.begin(), words.end(), s);
    assert(it != words.end());
    return 2 * static_cast<int>(it - words.begin()) + (empty_root ? 1 : 0);
}

set<string> expand(const string &w, size_t limit) {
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
        if (it != words.end()) rules.insert({static_cast<int>(it - words.begin()), i, j});
        return;
    }
    join(a.substr(1), b, c + a[0], i, j, rules);
    const string p = a.substr(0, 1) + b[0];
    if (p == "DD") c += 'U';
    else if (p == "DC") c += 'L';
    else if (p != "CU" && p != "DL" && p != "LD" && p != "UC") return;
    join(a.substr(1), b.substr(1), c, i, j, rules);
}

void build_rules() {
    array<set<string>, W> left, right;
    for (int i = 0; i < W; ++i) {
        left[i] = expand(words[i], 10);
        right[i] = expand(words[i], 6);
        fee[i] = 0;
        for (char letter : words[i]) fee[i] += (letter == 'U') ? -5 : (letter == 'D' ? 0 : 5);
    }
    set<Triple> rules;
    for (int i = 0; i < W; ++i)
        for (int j = 0; j < W; ++j)
            for (const auto &a : left[i])
                for (const auto &b : right[j])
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
        auto [i, j] = (k < S) ? pair<int, int>{k, k} : slots[k - S];
        for (auto [x1, y1] : inputs[i]) {
            for (auto [x2, y2] : inputs[j]) {
                auto [a, b] = encode(x1, x2);
                auto [c, d] = encode(y1, y2);
                if (b < 0 || d < 0) pairs.insert({k, a, b, c, d});
            }
        }
    }
    double_rules.assign(pairs.begin(), pairs.end());
    assert(single_rules.size() == 735 && double_rules.size() == 501);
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
            int scale = (i < S) ? 1 : 2;
            v[i] = (v[i] < -16 * scale) ? missing : min(v[i], 8 * scale);
        }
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
    for (int i = 0; i < N; ++i)
        if (a.v[i] > b.v[i]) return false;
    return true;
}

inline bool covers(const vector<Profile> &t0, const vector<Profile> &t1, const Profile &p) {
    const auto &tv = (p.t == 0) ? t0 : t1;
    for (const auto &a : tv) if (weaker(a, p)) return true;
    return false;
}

vector<Profile> find_tree_family() {
    struct Candidate : Profile { int born; };
    vector<Candidate> current{{leaf(), 0}};
    for (int round = 0; ; ++round) {
        auto next = current;
        bool changed = false;
        for (const auto &x : current) {
            for (const auto &y : current) {
                if (x.born != round && y.born != round) continue;
                auto z = merge_at_root(x, y);
                if (any_of(next.begin(), next.end(), [&](const auto &p) { return weaker(p, z); }))
                    continue;
                erase_if(next, [&](const auto &p) { return weaker(z, p); });
                next.push_back({z, round + 1});
                changed = true;
            }
        }
        if (!changed) return {current.begin(), current.end()};
        current.swap(next);
    }
}

int best_net(const Profile &p) {
    int b = -1000;
    for (int i = 0; i < W; ++i)
        if (p.v[2 * i] > missing) b = max(b, p.v[2 * i] - fee[i]);
    for (int k = S; k < N; ++k) {
        auto [i, j] = slots[k - S];
        if (p.v[k] > missing) {
            int diff = p.v[k] - (fee[i / 2] + fee[j / 2]);
            int implied = (diff >= 0) ? ((diff + 1) / 2) : (diff / 2);
            b = max(b, implied);
        }
    }
    return b;
}

int best_empty(const Profile &p) {
    int b = -1000;
    for (int i = 0; i < W; ++i)
        if (p.v[2 * i + 1] > missing) b = max(b, p.v[2 * i + 1] - fee[i]);
    return b;
}

Profile raw_graph_profile(int n, const vector<pair<int, int>> &edges, int root) {
    assert(n >= 1 && n <= 15);
    vector<vector<int>> adj(n);
    vector<int> adj_mask(n, 0);
    for (auto [u, v] : edges) {
        assert(u != v);
        adj[u].push_back(v);
        adj[v].push_back(u);
        adj_mask[u] |= (1 << v);
        adj_mask[v] |= (1 << u);
    }
    int NS = 1 << n;
    vector<uint8_t> indep(NS, 0);
    indep[0] = 1;
    int alpha = 0, alpha_minus = 0;
    for (int s = 1; s < NS; ++s) {
        int u = __builtin_ctz(s), rest = s ^ (1 << u);
        if (indep[rest] && (adj_mask[u] & rest) == 0) {
            indep[s] = 1;
            int pc = __builtin_popcount(s);
            alpha = max(alpha, pc);
            if (!((s >> root) & 1)) alpha_minus = max(alpha_minus, pc);
        }
    }
    vector<tuple<int, int, int>> jumps;
    for (int b = 0; b < n; ++b)
        for (int a : adj[b])
            for (int c : adj[b])
                if (a != c) jumps.push_back({a, b, c});
    map<string, int> wmap;
    for (int i = 0; i < W; ++i) wmap[words[i]] = i;

    Profile P;
    P.t = alpha - alpha_minus;
    set<pair<int, string>> vis;
    queue<pair<int, string>> q;
    int full = NS - 1;
    vis.insert({full, ""});
    q.push({full, ""});
    while (!q.empty()) {
        auto [m, ext] = q.front();
        q.pop();
        if (indep[m]) {
            auto it = wmap.find(ext);
            if (it != wmap.end()) {
                int ow = it->second, e0 = 1 - ((m >> root) & 1), g = __builtin_popcount(m);
                int val = n + 5 * (g - alpha);
                P.v[2 * ow + e0] = max(P.v[2 * ow + e0], val);
                if (e0 == 1) P.v[2 * ow] = max(P.v[2 * ow], val);
            }
        }
        for (auto [a, b, c] : jumps) {
            if (((m >> a) & 1) && ((m >> b) & 1) && !((m >> c) & 1)) {
                int nm = m ^ (1 << a) ^ (1 << b) ^ (1 << c);
                if (vis.insert({nm, ext}).second) q.push({nm, ext});
            }
        }
        if (ext.size() < 4) {
            bool occ = (m >> root) & 1;
            if (!occ) {
                int nm = m | (1 << root);
                string ne = ext + 'C';
                if (vis.insert({nm, ne}).second) q.push({nm, ne});
            } else {
                int nm = m ^ (1 << root);
                string ne = ext + 'D';
                if (vis.insert({nm, ne}).second) q.push({nm, ne});
                for (int y : adj[root]) {
                    int nmy = m ^ (1 << root) ^ (1 << y);
                    string ney = ext + (((m >> y) & 1) ? 'U' : 'L');
                    if (vis.insert({nmy, ney}).second) q.push({nmy, ney});
                }
            }
        }
    }
    P.normalize();
    return P;
}

Profile restrict_root_empty(const Profile &T1) {
    Profile R;
    R.t = T1.t;
    for (int i = 0; i < W; ++i) {
        R.v[2 * i] = T1.v[2 * i + 1];
        R.v[2 * i + 1] = T1.v[2 * i + 1];
    }
    R.v[N - 1] = T1.v[N - 1];
    R.normalize();
    return R;
}

int delta_id(int d10, int d01, int d11) {
    if (d10 == 0 && d01 == 0 && d11 == 0) return 0;
    if (d10 == 0 && d01 == 0 && d11 == 1) return 1;
    if (d10 == 1 && d01 == 0 && d11 == 1) return 2;
    if (d10 == 0 && d01 == 1 && d11 == 1) return 3;
    if (d10 == 1 && d01 == 1 && d11 == 1) return 4;
    if (d10 == 1 && d01 == 1 && d11 == 2) return 5;
    assert(false);
    return -1;
}

void clamp_pempL_cap(Profile &p, int lo_mult, int hi_mult) {
    for (int i = 0; i < N; ++i) {
        int scale = (i < S) ? 1 : 2;
        if (p.v[i] < lo_mult * scale) p.v[i] = missing;
        else if (p.v[i] > hi_mult * scale) p.v[i] = hi_mult * scale;
    }
}

void check_l1_l2(const vector<Profile> &trees) {
    int p0_cov = 0, min_be = 1000;
    for (size_t a = 0; a < trees.size(); ++a) {
        for (size_t b = 0; b < trees.size(); ++b) {
            Profile z = merge_at_root(trees[a], trees[b]);
            if (weaker(trees[0], z)) p0_cov++;
            if (a != 0) min_be = min(min_be, best_empty(z));
        }
    }
    assert(p0_cov == 0 && min_be >= 2);
    vector<int> le0, lt0;
    for (size_t h = 0; h < trees.size(); ++h) {
        int be = best_empty(merge_at_root(trees[0], trees[h]));
        if (be <= 0) le0.push_back((int)h);
        if (be < 0) lt0.push_back((int)h);
    }
    assert((le0 == vector<int>{7, 49, 59, 113, 114}));
    assert((lt0 == vector<int>{49, 113}));
    cout << "L1_L2 " << trees.size() << " p0_cov=" << p0_cov << " min_be_a_ne_0=" << min_be
         << " lt0=" << lt0.size() << "\n";
}

void check_l3_l4(const vector<Profile> &trees, const vector<Profile> &t0, const vector<Profile> &t1) {
    Profile pC4 = raw_graph_profile(4, {{0, 1}, {1, 2}, {2, 3}, {3, 0}}, 0);
    Profile pA5 = raw_graph_profile(5, {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 1}}, 0);
    Profile pA5_m = merge_at_root(leaf(), pC4);
    assert(best_net(pA5) == 0 && best_net(pA5_m) == 0 && weaker(pA5_m, pA5));

    // L3: C4 closure
    struct Cand : Profile { int born; };
    {
        vector<Cand> cur{{pC4, 0}};
        int rounds = 0;
        for (int r = 0; ; ++r) {
            auto nxt = cur;
            bool ch = false;
            for (const auto &u : cur) if (u.born == r) {
                for (const auto &tr : trees) for (int side = 0; side < 2; ++side) {
                    Profile z = (side == 0) ? merge_at_root(u, tr) : merge_at_root(tr, u);
                    assert(best_net(z) >= 0);
                    if (any_of(nxt.begin(), nxt.end(), [&](const auto &p) { return weaker(p, z); })) continue;
                    erase_if(nxt, [&](const auto &p) { return weaker(z, p); });
                    nxt.push_back({z, r + 1});
                    ch = true;
                }
            }
            rounds = r;
            if (!ch) break;
            cur.swap(nxt);
        }
        int cnt0 = 0;
        for (const auto &u : cur) if (best_net(u) == 0) {
            cnt0++;
            assert(weaker(u, pA5_m) && weaker(pA5_m, u));
        }
        assert(cur.size() == 781 && cnt0 == 1);
        cout << "L3 C4_closure=" << cur.size() << " rounds=" << rounds << " zero_cnt=" << cnt0 << "\n";
    }

    // L4: all non-isomorphic deg(c0)=2 unicyclic cores n=3..8 + pure cycles C5, C7..C12
    vector<vector<int>> trees_by_sz(9), all_rt;
    all_rt.push_back({});
    trees_by_sz[1].push_back(0);
    for (int sz = 2; sz <= 6; ++sz) {
        set<vector<int>> uniq;
        auto gen = [&](auto &self, int rem, int min_id, vector<int> &cur) -> void {
            if (rem == 0) { uniq.insert(cur); return; }
            for (int s = 1; s <= rem; ++s)
                for (int cid : trees_by_sz[s]) if (cid >= min_id) {
                    cur.push_back(cid);
                    self(self, rem - s, cid, cur);
                    cur.pop_back();
                }
        };
        vector<int> cur;
        gen(gen, sz - 1, 0, cur);
        for (const auto &v : uniq) {
            int id = (int)all_rt.size();
            all_rt.push_back(v);
            trees_by_sz[sz].push_back(id);
        }
    }

    vector<Profile> uncov;
    set<pair<int, array<int, N>>> distinct;
    int total_cores = 0;
    for (int n = 3; n <= 8; ++n) {
        for (int k = 3; k <= n; ++k) {
            vector<int> sizes(k - 1);
            auto comp = [&](auto &self, int idx, int rem) -> void {
                if (idx == k - 1) {
                    if (rem != 0) return;
                    vector<int> t_ids(k - 1);
                    auto prod = [&](auto &self2, int p) -> void {
                        if (p == k - 1) {
                            vector<int> rev = t_ids;
                            reverse(rev.begin(), rev.end());
                            if (t_ids > rev) return;
                            total_cores++;
                            vector<pair<int, int>> edges;
                            for (int i = 0; i < k; ++i) edges.push_back({i, (i + 1) % k});
                            int nxt = k;
                            auto add_t = [&](auto &self3, int tid, int r) -> void {
                                for (int cid : all_rt[tid]) {
                                    int id = nxt++;
                                    edges.push_back({r, id});
                                    self3(self3, cid, id);
                                }
                            };
                            for (int i = 0; i < k - 1; ++i) add_t(add_t, t_ids[i], i + 1);
                            Profile pr = raw_graph_profile(n, edges, 0);
                            distinct.insert({pr.t, pr.v});
                            if (!covers(t0, t1, pr)) {
                                bool dup = false;
                                for (const auto &uc : uncov)
                                    if (uc.t == pr.t && uc.v == pr.v) { dup = true; break; }
                                if (!dup) uncov.push_back(pr);
                            }
                            return;
                        }
                        for (int tid : trees_by_sz[sizes[p]]) {
                            t_ids[p] = tid;
                            self2(self2, p + 1);
                        }
                    };
                    prod(prod, 0);
                    return;
                }
                for (int s = 1; s <= rem - (k - 1 - 1 - idx); ++s) {
                    sizes[idx] = s;
                    self(self, idx + 1, rem - s);
                }
            };
            comp(comp, 0, n - 1);
        }
    }
    assert(total_cores == 183 && distinct.size() == 137 && uncov.size() == 5);
    for (int k : {5, 7, 8, 9, 10, 11, 12}) {
        vector<pair<int, int>> edges;
        for (int i = 0; i < k; ++i) edges.push_back({i, (i + 1) % k});
        assert(covers(t0, t1, raw_graph_profile(k, edges, 0)));
    }

    vector<Cand> cur;
    for (const auto &u : uncov) {
        if (any_of(cur.begin(), cur.end(), [&](const auto &p) { return weaker(p, u); })) continue;
        erase_if(cur, [&](const auto &p) { return weaker(u, p); });
        cur.push_back({u, 0});
    }
    int rounds = 0;
    for (int r = 0; ; ++r) {
        auto nxt = cur;
        bool ch = false;
        for (const auto &u : cur) if (u.born == r) {
            for (const auto &tr : trees) for (int side = 0; side < 2; ++side) {
                Profile z = (side == 0) ? merge_at_root(u, tr) : merge_at_root(tr, u);
                assert(best_net(z) >= 0);
                if (covers(t0, t1, z)) continue;
                if (any_of(nxt.begin(), nxt.end(), [&](const auto &p) { return weaker(p, z); })) continue;
                erase_if(nxt, [&](const auto &p) { return weaker(z, p); });
                nxt.push_back({z, r + 1});
                ch = true;
            }
        }
        rounds = r;
        if (!ch) break;
        cur.swap(nxt);
    }
    int cnt0 = 0, min_pos = 1000;
    for (const auto &u : cur) {
        int bn = best_net(u);
        if (bn == 0) { cnt0++; assert(weaker(u, pA5_m) && weaker(pA5_m, u)); }
        else min_pos = min(min_pos, bn);
    }
    assert(cur.size() == 304 && cnt0 == 1 && min_pos == 2);
    cout << "L4 cores_n3_8=" << total_cores << " distinct=" << distinct.size()
         << " uncov_init=" << uncov.size() << " closure=" << cur.size()
         << " rounds=" << rounds << " zero_cnt=" << cnt0 << " min_pos=" << min_pos << "\n";
}

void check_r3_3_shifted(const vector<Profile> &trees, const vector<Profile> &t0, const vector<Profile> &t1) {
    int min_t270 = 999;
    for (const auto &tr : trees) min_t270 = min(min_t270, best_net(tr));
    assert(min_t270 == 1);

    struct Cand : Profile { int born; };
    vector<Cand> cur;
    int already = 0;
    for (const auto &q : trees) if (q.t == 1) {
        Profile p = q;
        p.t = 0;
        for (int i = 0; i < S; ++i) if (p.v[i] > missing) p.v[i] += 5;
        for (int i = S; i < N; ++i) if (p.v[i] > missing) p.v[i] += 10;
        p.normalize();
        if (covers(t0, t1, p)) { already++; continue; }
        if (any_of(cur.begin(), cur.end(), [&](const auto &x) { return weaker(x, p); })) continue;
        erase_if(cur, [&](const auto &x) { return weaker(p, x); });
        cur.push_back({p, 0});
    }
    int min_bn = 999, rounds = 0;
    for (const auto &c : cur) min_bn = min(min_bn, best_net(c));
    for (int r = 0; ; ++r) {
        auto nxt = cur;
        bool ch = false;
        for (const auto &u : cur) if (u.born == r) {
            for (const auto &tr : trees) for (int side = 0; side < 2; ++side) {
                Profile z = (side == 0) ? merge_at_root(u, tr) : merge_at_root(tr, u);
                min_bn = min(min_bn, best_net(z));
                assert(best_net(z) >= 0);
                if (covers(t0, t1, z)) continue;
                if (any_of(nxt.begin(), nxt.end(), [&](const auto &x) { return weaker(x, z); })) continue;
                erase_if(nxt, [&](const auto &x) { return weaker(z, x); });
                nxt.push_back({z, r + 1});
                ch = true;
            }
        }
        rounds = r;
        if (!ch) break;
        cur.swap(nxt);
    }
    assert(already == 121 && rounds == 8 && cur.size() == 100 && min_bn == 2);
    cout << "R3_3 T270_min_bn=" << min_t270 << " shifted165_in_T270=" << already
         << " closure=" << cur.size() << " rounds=" << rounds << " min_bn=" << min_bn << "\n";
}

void check_case1_complete(const vector<Profile> &trees, const vector<Profile> &t0, const vector<Profile> &t1) {
    struct State { int d10, d01, d11; Profile p_any, p_empL; int born; };
    Profile lf = leaf();
    auto close_state = [&](const State &H) {
        Profile T_any = merge_at_root(lf, H.p_any);
        Profile U = merge_at_root(lf, H.p_empL);
        int t_U0 = max(0, 1 - H.d11), diff = (1 - H.d01) - t_U0;
        assert(diff == 0 || diff == 1);
        U.t = t_U0;
        for (int i = 0; i < S; ++i) if (U.v[i] > missing) U.v[i] += 5 * diff;
        for (int i = 0; i < W; ++i) if (T_any.v[2 * i + 1] > missing) {
            int val = T_any.v[2 * i + 1] + 5 * diff;
            U.v[2 * i] = max(U.v[2 * i], val);
            U.v[2 * i + 1] = max(U.v[2 * i + 1], val);
        }
        for (int i = S; i < N; ++i) if (U.v[i] > missing) U.v[i] += 10 * diff;
        if (T_any.v[N - 1] > missing) U.v[N - 1] = max(U.v[N - 1], T_any.v[N - 1] + 10 * diff);
        U.normalize();
        return U;
    };

    array<vector<State>, 6> buckets;
    auto insert_state = [&](const State &st) {
        if (covers(t0, t1, st.p_empL)) return false;
        int b = delta_id(st.d10, st.d01, st.d11);
        auto &vec = buckets[b];
        for (const auto &q : vec)
            if (weaker(q.p_any, st.p_any) && weaker(q.p_empL, st.p_empL)) return false;
        erase_if(vec, [&](const State &q) {
            return weaker(st.p_any, q.p_any) && weaker(st.p_empL, q.p_empL);
        });
        vec.push_back(st);
        return true;
    };

    int base_min = 999;
    for (size_t i = 0; i < trees.size(); ++i) for (size_t j = 0; j < trees.size(); ++j) {
        State st{trees[i].t * (1 - trees[j].t), trees[j].t * (1 - trees[i].t),
                 trees[i].t + trees[j].t - trees[i].t * trees[j].t,
                 merge_at_root(trees[j], trees[i]),
                 merge_at_root(trees[j], restrict_root_empty(trees[i])), 0};
        clamp_pempL_cap(st.p_empL, -8, 4);
        int bn = best_net(close_state(st));
        base_min = min(base_min, bn);
        assert(bn >= 0);
        insert_state(st);
    }
    int r0_min = 999, rge1_min = 999, conv_r = -1;
    for (int r = 0; r < 200; ++r) {
        vector<State> todo;
        for (const auto &v : buckets) for (const auto &s : v) if (s.born == r) todo.push_back(s);
        if (todo.empty()) { conv_r = r; break; }
        for (const auto &c : todo) for (size_t ti = 0; ti < trees.size(); ++ti) {
            int b = c.d01 * trees[ti].t, bL = (c.d11 - c.d10) * trees[ti].t;
            State Z{c.d10 - b + bL, trees[ti].t * (1 - c.d01), c.d10 + trees[ti].t - b,
                    merge_at_root(trees[ti], c.p_any), merge_at_root(trees[ti], c.p_empL), r + 1};
            clamp_pempL_cap(Z.p_empL, -8, 4);
            assert(Z.p_empL.t == Z.d01);
            int bn = best_net(close_state(Z));
            assert(bn >= 0);
            if (r == 0) r0_min = min(r0_min, bn);
            else rge1_min = min(rge1_min, bn);
            if (!covers(t0, t1, Z.p_empL)) insert_state(Z);
        }
    }
    size_t tot = 0;
    for (const auto &v : buckets) tot += v.size();
    assert(conv_r == 72 && tot == 7087 && base_min >= 2 && r0_min == 0 && rge1_min >= 1);
    cout << "CASE1 states=" << tot << " conv_round=" << conv_r << " k3_min=" << base_min
         << " k4_min=" << r0_min << " k5plus_min=" << rge1_min << "\n";
}

set<string> expand_wL(const string &w, size_t limit) {
    set<string> all;
    vector<string> todo{w};
    while (!todo.empty()) {
        string a = todo.back();
        todo.pop_back();
        if (!all.insert(a).second || a.size() + 2 > limit) continue;
        for (size_t i = 0; i <= a.size(); ++i) {
            auto ins = [&](bool full) {
                todo.push_back(a.substr(0, i) + (full ? "DC" : "CD") + a.substr(i));
            };
            if (i > 0) ins(a[i - 1] == 'C');
            if (i < a.size()) ins(a[i] != 'C');
        }
    }
    return all;
}

struct CloseRule { int out_w, lw_slot, wR, wL, need_both_emp; };

vector<CloseRule> build_k3_rules() {
    const vector<string> WL = {"", "D", "U", "C", "L"};
    vector<tuple<string, int, int>> lwords = {
        {"", 0, index_of("")}, {"D", 0, index_of("D")},
        {"D", 1, index_of("D_")}, {"DC", 0, index_of("DC")}
    };
    auto do_join = [&](const string &a, const string &b, size_t lim) {
        set<string> out;
        auto rec = [&](auto &&self, size_t ai, size_t bi, string c) -> void {
            if (a.size() - ai < b.size() - bi || c.size() + (a.size() - ai) - (b.size() - bi) > lim) return;
            if (bi == b.size()) { out.insert(c + a.substr(ai)); return; }
            self(self, ai + 1, bi, c + a[ai]);
            string p = a.substr(ai, 1) + b[bi];
            if (p == "DD") self(self, ai + 1, bi + 1, c + 'U');
            else if (p == "DC") self(self, ai + 1, bi + 1, c + 'L');
            else if (p == "CU" || p == "DL" || p == "LD" || p == "UC")
                self(self, ai + 1, bi + 1, c);
        };
        rec(rec, 0, 0, "");
        return out;
    };
    array<set<string>, W> expR;
    for (int r = 0; r < W; ++r) expR[r] = expand(words[r], 6);
    array<set<string>, 5> expL;
    for (int l = 0; l < 5; ++l) expL[l] = expand_wL(WL[l], 4);
    set<tuple<int, int, int, int, int>> uniq;
    for (const auto &[lw, emp0, lslot] : lwords) {
        for (const auto &la : expand(lw, 8)) {
            for (int r = 0; r < W; ++r) {
                set<string> mids;
                for (const auto &rb : expR[r]) {
                    auto j1 = do_join(la, rb, 6);
                    mids.insert(j1.begin(), j1.end());
                }
                for (const auto &mid : mids) {
                    for (int l = 0; l < 5; ++l) {
                        for (const auto &lb : expL[l]) {
                            for (const auto &fin : do_join(mid, lb, 4)) {
                                auto it = find(words.begin(), words.end(), fin);
                                if (it != words.end())
                                    uniq.insert({static_cast<int>(it - words.begin()), lslot, r, l, 1 - emp0});
                            }
                        }
                    }
                }
            }
        }
    }
    vector<CloseRule> res;
    for (auto [ow, ls, r, l, nb] : uniq) res.push_back({ow, ls, r, l, nb});
    return res;
}

void check_k3_complete(const vector<Profile> &trees) {
    vector<bool> safe2(trees.size(), true);
    for (size_t i = 0; i < trees.size(); ++i) if (best_net(trees[i]) < 2) safe2[i] = false;
    for (;;) {
        bool ch = false;
        for (size_t i = 0; i < trees.size(); ++i) if (safe2[i]) {
            for (size_t j = 0; j < trees.size(); ++j) for (int s = 0; s < 2; ++s) {
                Profile z = (s == 0) ? merge_at_root(trees[i], trees[j]) : merge_at_root(trees[j], trees[i]);
                if (best_net(z) < 2 || !any_of(trees.begin(), trees.end(), [&](const auto &p) {
                    return safe2[&p - trees.data()] && weaker(p, z);
                })) {
                    safe2[i] = false; ch = true; break;
                }
            }
            if (!safe2[i]) break;
        }
        if (!ch) break;
    }
    vector<Profile> s2_0, s2_1;
    for (size_t i = 0; i < trees.size(); ++i) if (safe2[i]) (trees[i].t == 0 ? s2_0 : s2_1).push_back(trees[i]);

    auto crules = build_k3_rules();
    const vector<string> WL = {"", "D", "U", "C", "L"};
    Profile lf = leaf(), c3_raw = raw_graph_profile(3, {{0, 1}, {1, 2}, {2, 0}}, 0);
    auto build_k3_U0 = [&](const Profile &T1, const Profile &T2) {
        int d01 = T2.t * (1 - T1.t), d11 = T1.t + T2.t - T1.t * T2.t;
        Profile p_any = merge_at_root(T2, T1), p_empL = merge_at_root(T2, restrict_root_empty(T1));
        Profile T_any = merge_at_root(lf, p_any), U = merge_at_root(lf, p_empL);
        int t_U0 = max(0, 1 - d11), diff = (1 - d01) - t_U0;
        U.t = t_U0;
        for (int i = 0; i < S; ++i) if (U.v[i] > missing) U.v[i] += 5 * diff;
        for (int i = 0; i < W; ++i) if (T_any.v[2 * i + 1] > missing) {
            int val = T_any.v[2 * i + 1] + 5 * diff;
            U.v[2 * i] = max(U.v[2 * i], val);
            U.v[2 * i + 1] = max(U.v[2 * i + 1], val);
        }
        for (int i = S; i < N; ++i) if (U.v[i] > missing) U.v[i] += 10 * diff;
        if (T_any.v[N - 1] > missing) U.v[N - 1] = max(U.v[N - 1], T_any.v[N - 1] + 10 * diff);
        array<array<array<int, 2>, 5>, W> tbl;
        for (auto &a : tbl) for (auto &b : a) b.fill(missing);
        int bonus2 = 5 * T1.t * T2.t;
        for (int l = 0; l < 3; ++l) {
            int i1 = index_of(WL[l]);
            for (int r = 0; r < W; ++r) for (int e1 = 0; e1 <= 1; ++e1) for (int e2 = 0; e2 <= 1; ++e2) {
                if (!e1 && !e2) continue;
                int v1 = T1.v[i1 + e1], v2 = T2.v[2 * r + e2];
                if (v1 == missing || v2 == missing) continue;
                tbl[r][l][0] = max(tbl[r][l][0], v1 + v2 + bonus2);
                if (e1 && e2) tbl[r][l][1] = max(tbl[r][l][1], v1 + v2 + bonus2);
            }
        }
        int bonus_c0 = 5 * (1 - t_U0);
        for (const auto &cr : crules) {
            int fv = lf.v[cr.lw_slot], hv = tbl[cr.wR][cr.wL][cr.need_both_emp];
            if (fv == missing || hv == missing) continue;
            int sc = fv + hv + bonus_c0;
            U.v[2 * cr.out_w] = max(U.v[2 * cr.out_w], sc);
            if (!cr.need_both_emp) U.v[2 * cr.out_w + 1] = max(U.v[2 * cr.out_w + 1], sc);
        }
        U.normalize();
        return U;
    };

    struct Cand : Profile { int born; };
    vector<Cand> u3;
    int min_bn = 999;
    for (size_t i = 0; i < trees.size(); ++i) for (size_t j = i; j < trees.size(); ++j) {
        Profile U0 = (i == 0 && j == 0) ? c3_raw : [&]() {
            Profile Ua = build_k3_U0(trees[i], trees[j]), Ub = build_k3_U0(trees[j], trees[i]);
            for (int c = 0; c < N; ++c) Ua.v[c] = max(Ua.v[c], Ub.v[c]);
            Ua.normalize();
            return Ua;
        }();
        min_bn = min(min_bn, best_net(U0));
        if (covers(s2_0, s2_1, U0)) continue;
        if (any_of(u3.begin(), u3.end(), [&](const auto &q) { return weaker(q, U0); })) continue;
        erase_if(u3, [&](const auto &q) { return weaker(U0, q); });
        u3.push_back({U0, 0});
    }
    int rounds = 0;
    for (int r = 0; r < 60; ++r) {
        auto nxt = u3;
        bool ch = false;
        for (const auto &u : u3) if (u.born == r) {
            for (size_t ti = 0; ti < trees.size(); ++ti) for (int side = 0; side < 2; ++side) {
                Profile z = (side == 0) ? merge_at_root(u, trees[ti]) : merge_at_root(trees[ti], u);
                min_bn = min(min_bn, best_net(z));
                if (covers(s2_0, s2_1, z)) continue;
                if (any_of(nxt.begin(), nxt.end(), [&](const auto &q) { return weaker(q, z); })) continue;
                erase_if(nxt, [&](const auto &q) { return weaker(z, q); });
                nxt.push_back({z, r + 1});
                ch = true;
            }
        }
        rounds = r;
        if (!ch) break;
        u3.swap(nxt);
    }
    assert(min_bn == 2 && u3.size() == 578 && rounds == 35);
    cout << "K3_COMPLETE final=" << u3.size() << " rounds=" << rounds << " global_min_bn=" << min_bn << "\n";
}

Profile exact_c4_T(const Profile &T) {
    assert(T.t == 0);
    Profile Uex;
    Uex.t = 0;
    vector<int> adj[4] = {{1, 3}, {0, 2}, {1, 3}, {0, 2}};
    vector<tuple<int, int, int>> jumps;
    for (int b = 0; b < 4; ++b)
        for (int a : adj[b]) for (int c : adj[b]) if (a != c) jumps.push_back({a, b, c});
    map<string, int> wmap;
    for (int i = 0; i < W; ++i) wmap[words[i]] = i;
    for (int wi = 0; wi < W; ++wi) {
        for (int e2 = 0; e2 <= 1; ++e2) {
            int ft = T.v[2 * wi + e2];
            if (ft == missing) continue;
            for (const string &s : expand(words[wi], 6)) {
                struct Node { int mask, pos; string ext; };
                set<tuple<int, int, string>> vis;
                queue<Node> q;
                vis.insert({15, 0, ""});
                q.push({15, 0, ""});
                while (!q.empty()) {
                    auto [m, pos, ext] = q.front();
                    q.pop();
                    if (pos == (int)s.size() && ((m >> 2) & 1) == (1 - e2)) {
                        bool ind = true;
                        for (int u = 0; u < 4; ++u)
                            if ((m >> u) & 1) for (int v : adj[u]) if ((m >> v) & 1) ind = false;
                        if (ind) {
                            auto it = wmap.find(ext);
                            if (it != wmap.end()) {
                                int ow = it->second, e0 = 1 - (m & 1);
                                int g013 = (m & 1) + ((m >> 1) & 1) + ((m >> 3) & 1);
                                int val = ft + 3 + 5 * (g013 - 2);
                                Uex.v[2 * ow + e0] = max(Uex.v[2 * ow + e0], val);
                                if (e0 == 1) Uex.v[2 * ow] = max(Uex.v[2 * ow], val);
                            }
                        }
                    }
                    if (pos < (int)s.size() && ((m >> 2) & 1)) {
                        if (s[pos] == 'U') {
                            for (int b : {1, 3}) if (!((m >> b) & 1)) {
                                int nm = m ^ (1 << 2) ^ (1 << b);
                                if (vis.insert({nm, pos + 1, ext}).second) q.push({nm, pos + 1, ext});
                            }
                        } else if (s[pos] == 'L') {
                            for (int b : {1, 3}) if ((m >> b) & 1) {
                                int nm = m ^ (1 << 2) ^ (1 << b);
                                if (vis.insert({nm, pos + 1, ext}).second) q.push({nm, pos + 1, ext});
                            }
                        }
                    }
                    for (auto [a, b, c] : jumps) {
                        if (((m >> a) & 1) && ((m >> b) & 1) && !((m >> c) & 1)) {
                            int nm = m ^ (1 << a) ^ (1 << b) ^ (1 << c), npos = pos;
                            if (a == 2 || b == 2) {
                                if (pos < (int)s.size() && s[pos] == 'D') npos = pos + 1;
                                else continue;
                            } else if (c == 2) {
                                if (pos < (int)s.size() && s[pos] == 'C') npos = pos + 1;
                                else continue;
                            }
                            if (vis.insert({nm, npos, ext}).second) q.push({nm, npos, ext});
                        }
                    }
                    if (ext.size() < 4) {
                        if (!(m & 1)) {
                            int nm = m | 1;
                            string ne = ext + 'C';
                            if (vis.insert({nm, pos, ne}).second) q.push({nm, pos, ne});
                        } else {
                            int nm = m ^ 1;
                            string ne = ext + 'D';
                            if (vis.insert({nm, pos, ne}).second) q.push({nm, pos, ne});
                            for (int y : {1, 3}) {
                                int nmy = m ^ 1 ^ (1 << y);
                                string ney = ext + (((m >> y) & 1) ? 'U' : 'L');
                                if (vis.insert({nmy, pos, ney}).second) q.push({nmy, pos, ney});
                            }
                        }
                    }
                }
            }
        }
    }
    Uex.normalize();
    return Uex;
}

vector<CloseRule> build_strict_close_rules() {
    const vector<string> WL = {"", "D", "U", "C", "L"};
    vector<tuple<string, int, int>> lwords = {
        {"", 0, index_of("")}, {"D", 0, index_of("D")},
        {"D", 1, index_of("D_")}, {"DC", 0, index_of("DC")}
    };
    auto do_join = [&](const string &a, const string &b, size_t lim) {
        set<string> out;
        auto rec = [&](auto &&self, size_t ai, size_t bi, string c) -> void {
            if (a.size() - ai < b.size() - bi || c.size() + (a.size() - ai) - (b.size() - bi) > lim) return;
            if (bi == b.size()) { out.insert(c + a.substr(ai)); return; }
            self(self, ai + 1, bi, c + a[ai]);
            string p = a.substr(ai, 1) + b[bi];
            if (p == "DD") self(self, ai + 1, bi + 1, c + 'U');
            else if (p == "DC") self(self, ai + 1, bi + 1, c + 'L');
            else if (p == "CU" || p == "DL" || p == "LD" || p == "UC")
                self(self, ai + 1, bi + 1, c);
        };
        rec(rec, 0, 0, "");
        return out;
    };
    array<set<string>, W> expR;
    for (int r = 0; r < W; ++r) expR[r] = expand(words[r], 6);
    array<set<string>, 5> expL;
    for (int l = 0; l < 5; ++l) expL[l] = expand_wL(WL[l], 4);
    set<tuple<int, int, int, int, int>> uniq;
    for (const auto &[lw, emp0, lslot] : lwords) {
        for (const auto &la : expand(lw, 8)) {
            for (size_t sp = 0; sp <= la.size(); ++sp) {
                string la_R = la.substr(0, sp), la_L = la.substr(sp);
                for (int r = 0; r < W; ++r) {
                    set<string> mR, mR2;
                    for (const auto &rb : expR[r]) {
                        auto j1 = do_join(la_R, rb, 4);
                        mR.insert(j1.begin(), j1.end());
                        auto j2 = do_join(la_L, rb, 4);
                        mR2.insert(j2.begin(), j2.end());
                    }
                    if (mR.empty() && mR2.empty()) continue;
                    for (int l = 0; l < 5; ++l) {
                        if (!mR.empty()) {
                            set<string> mL;
                            for (const auto &lb : expL[l]) {
                                auto j2 = do_join(la_L, lb, 4);
                                mL.insert(j2.begin(), j2.end());
                            }
                            for (const auto &m1 : mR) for (const auto &m2 : mL) {
                                string fin = m1 + m2;
                                if (fin.size() <= 4) {
                                    auto it = find(words.begin(), words.end(), fin);
                                    if (it != words.end()) uniq.insert({static_cast<int>(it - words.begin()), lslot, r, l, 1 - emp0});
                                }
                            }
                        }
                        if (!mR2.empty()) {
                            set<string> mL2;
                            for (const auto &lb : expL[l]) {
                                auto j2 = do_join(la_R, lb, 4);
                                mL2.insert(j2.begin(), j2.end());
                            }
                            for (const auto &m2 : mL2) for (const auto &m1 : mR2) {
                                string fin = m2 + m1;
                                if (fin.size() <= 4) {
                                    auto it = find(words.begin(), words.end(), fin);
                                    if (it != words.end()) uniq.insert({static_cast<int>(it - words.begin()), lslot, r, l, 1 - emp0});
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    vector<CloseRule> res;
    for (auto [ow, ls, r, l, nb] : uniq) res.push_back({ow, ls, r, l, nb});
    return res;
}

void check_k45_complete(const vector<Profile> &trees, const vector<Profile> &t0, const vector<Profile> &t1) {
    int M = (int)trees.size();
    Profile lf = leaf();
    Profile c4p = raw_graph_profile(4, {{0, 1}, {1, 2}, {2, 3}, {3, 0}}, 0);
    auto crules = build_strict_close_rules();

    vector<Profile> Uex_t0(M);
    for (int i = 0; i < M; ++i)
        if (trees[i].t == 0) Uex_t0[i] = exact_c4_T(trees[i]);

    vector<int> tier(M);
    int cntT[4] = {0, 0, 0, 0};
    for (int i = 0; i < M; ++i) {
        if (trees[i].v[3] > 0) tier[i] = 0;
        else if (i == 0) tier[i] = 1;
        else if (trees[i].v[3] > missing) tier[i] = 2;
        else tier[i] = 3;
        cntT[tier[i]]++;
    }
    assert(cntT[0] == 122 && cntT[1] == 1 && cntT[2] == 75 && cntT[3] == 72);

    auto make_fixed_wL_H2 = [&](const Profile &T1, const Profile &T2, const string &wL, bool req_eL1) {
        Profile P;
        P.t = T2.t * (1 - T1.t);
        int i1 = index_of(wL), bonus = 5 * T1.t * T2.t;
        for (int r = 0; r < W; ++r) {
            for (int e2 = 0; e2 <= 1; ++e2) {
                int best = missing;
                for (int e1 = (req_eL1 ? 1 : 0); e1 <= 1; ++e1) {
                    if (!e1 && !e2) continue;
                    if (T1.v[i1 + e1] > missing && T2.v[2 * r + e2] > missing)
                        best = max(best, T1.v[i1 + e1] + T2.v[2 * r + e2] + bonus);
                }
                P.v[2 * r + e2] = best;
            }
        }
        if (T1.v[i1 + 1] > missing)
            for (int k = S; k < N; ++k)
                if (T2.v[k] > missing) P.v[k] = T2.v[k] + 2 * (T1.v[i1 + 1] + bonus);
        P.normalize();
        return P;
    };

    struct State {
        int d10 = 0, d01 = 0, d11 = 0;
        Profile p_any, p_empL, pD_any, pD_empL, pU_any, pU_empL;
        int born = 0;
    };
    auto make_H2 = [&](int i, int j) {
        return State{trees[i].t * (1 - trees[j].t), trees[j].t * (1 - trees[i].t),
                     trees[i].t + trees[j].t - trees[i].t * trees[j].t,
                     merge_at_root(trees[j], trees[i]),
                     merge_at_root(trees[j], restrict_root_empty(trees[i])),
                     make_fixed_wL_H2(trees[i], trees[j], "D", false),
                     make_fixed_wL_H2(trees[i], trees[j], "D", true),
                     make_fixed_wL_H2(trees[i], trees[j], "U", false),
                     make_fixed_wL_H2(trees[i], trees[j], "U", true), 0};
    };
    auto extend_st = [&](const State &c, int ti) {
        int b = c.d01 * trees[ti].t, bL = (c.d11 - c.d10) * trees[ti].t;
        return State{c.d10 - b + bL, trees[ti].t * (1 - c.d01), c.d10 + trees[ti].t - b,
                     merge_at_root(trees[ti], c.p_any), merge_at_root(trees[ti], c.p_empL),
                     merge_at_root(trees[ti], c.pD_any), merge_at_root(trees[ti], c.pD_empL),
                     merge_at_root(trees[ti], c.pU_any), merge_at_root(trees[ti], c.pU_empL), 0};
    };
    auto close_st = [&](const State &H) {
        Profile T_any = merge_at_root(lf, H.p_any), U = merge_at_root(lf, H.p_empL);
        int t_U0 = max(0, 1 - H.d11), diff = (1 - H.d01) - t_U0;
        assert(diff == 0 || diff == 1);
        U.t = t_U0;
        for (int i = 0; i < S; ++i) if (U.v[i] > missing) U.v[i] += 5 * diff;
        for (int i = 0; i < W; ++i) if (T_any.v[2 * i + 1] > missing) {
            int val = T_any.v[2 * i + 1] + 5 * diff;
            U.v[2 * i] = max(U.v[2 * i], val);
            U.v[2 * i + 1] = max(U.v[2 * i + 1], val);
        }
        for (int i = S; i < N; ++i) if (U.v[i] > missing) U.v[i] += 10 * diff;
        if (T_any.v[N - 1] > missing) U.v[N - 1] = max(U.v[N - 1], T_any.v[N - 1] + 10 * diff);
        for (const auto &cr : crules) {
            int fv = lf.v[cr.lw_slot];
            if (fv == missing) continue;
            const Profile *P = nullptr;
            if (cr.wL == 0) P = cr.need_both_emp ? &H.p_empL : &H.p_any;
            else if (cr.wL == 1) P = cr.need_both_emp ? &H.pD_empL : &H.pD_any;
            else if (cr.wL == 2) P = cr.need_both_emp ? &H.pU_empL : &H.pU_any;
            else continue;
            int hv = cr.need_both_emp ? P->v[2 * cr.wR + 1] : max(P->v[2 * cr.wR], P->v[2 * cr.wR + 1]);
            if (hv == missing) continue;
            int sc = fv + hv + 5 * (1 - t_U0);
            U.v[2 * cr.out_w] = max(U.v[2 * cr.out_w], sc);
            if (!cr.need_both_emp) U.v[2 * cr.out_w + 1] = max(U.v[2 * cr.out_w + 1], sc);
        }
        U.normalize();
        return U;
    };

    struct Cand : Profile { int born; };
    for (int tr = 0; tr < 4; ++tr) {
        array<vector<State>, 6> buckets;
        auto insert_state = [&](const State &st, int rnd) {
            if (covers(t0, t1, st.p_empL)) return false;
            int b = delta_id(st.d10, st.d01, st.d11);
            auto &vec = buckets[b];
            for (const auto &q : vec) {
                if (q.born == 0 && rnd > 0) continue;
                if (weaker(q.p_any, st.p_any) && weaker(q.p_empL, st.p_empL)
                    && weaker(q.pD_any, st.pD_any) && weaker(q.pD_empL, st.pD_empL)
                    && weaker(q.pU_any, st.pU_any) && weaker(q.pU_empL, st.pU_empL))
                    return false;
            }
            State cp = st;
            cp.born = rnd;
            vec.push_back(cp);
            return true;
        };
        for (int i = 0; i < M; ++i)
            if (tier[i] == tr)
                for (int j = 0; j < M; ++j)
                    insert_state(make_H2(i, j), 0);

        vector<Cand> u_cores;
        auto add_u0 = [&](const Profile &U0) {
            assert(best_net(U0) >= 0);
            if (covers(t0, t1, U0)) return;
            if (any_of(u_cores.begin(), u_cores.end(), [&](const auto &q) { return weaker(q, U0); })) return;
            erase_if(u_cores, [&](const auto &q) { return weaker(U0, q); });
            u_cores.push_back({U0, 0});
        };

        if (tr == 1) {
            vector<State> h2_0(M);
            for (int j = 0; j < M; ++j) h2_0[j] = make_H2(0, j);
            array<vector<State>, 6> buckets_h3;
            for (int j = 0; j < M; ++j) {
                for (int k = 0; k < M; ++k) {
                    State Z4 = extend_st(h2_0[j], k);
                    if (!covers(t0, t1, Z4.p_empL)) {
                        Profile U0 = close_st(Z4);
                        if (j == 0 && k == 0) {
                            for (int x = 0; x < N; ++x) U0.v[x] = max(U0.v[x], c4p.v[x]);
                            U0.normalize();
                        }
                        if (k == 0 && trees[j].t == 0) {
                            for (int x = 0; x < N; ++x) U0.v[x] = max(U0.v[x], Uex_t0[j].v[x]);
                            U0.normalize();
                        }
                        add_u0(U0);
                        int b = delta_id(Z4.d10, Z4.d01, Z4.d11);
                        bool dom = false;
                        for (const auto &q : buckets_h3[b]) {
                            if (weaker(q.p_any, Z4.p_any) && weaker(q.p_empL, Z4.p_empL)
                                && weaker(q.pD_any, Z4.pD_any) && weaker(q.pD_empL, Z4.pD_empL)
                                && weaker(q.pU_any, Z4.pU_any) && weaker(q.pU_empL, Z4.pU_empL)) {
                                dom = true; break;
                            }
                        }
                        if (!dom) buckets_h3[b].push_back(Z4);
                    }
                    if (j <= k) {
                        State Z5a = extend_st(Z4, 0);
                        State Z5b = extend_st(extend_st(h2_0[k], j), 0);
                        if (!covers(t0, t1, Z5a.p_empL) && !covers(t0, t1, Z5b.p_empL)) {
                            Profile Ua = close_st(Z5a), Ub = close_st(Z5b);
                            assert(Ua.t == Ub.t);
                            for (int x = 0; x < N; ++x) Ua.v[x] = max(Ua.v[x], Ub.v[x]);
                            Ua.normalize();
                            add_u0(Ua);
                        }
                    }
                }
            }
            for (int b = 0; b < 6; ++b)
                for (const auto &c : buckets_h3[b])
                    for (int l = 0; l < M; ++l) if (tier[l] >= 2) {
                        State Z5 = extend_st(c, l);
                        if (!covers(t0, t1, Z5.p_empL)) add_u0(close_st(Z5));
                    }
        } else {
            for (int r = 0; r < 2; ++r) {
                vector<State> todo;
                for (const auto &v : buckets) for (const auto &s : v) if (s.born == r) todo.push_back(s);
                for (const auto &c : todo) for (int ti = 0; ti < M; ++ti) {
                    State Z = extend_st(c, ti);
                    if (r == 0) insert_state(Z, 1);
                    if (tier[ti] >= tr && (r > 0 || ti > 0) && !covers(t0, t1, Z.p_empL))
                        add_u0(close_st(Z));
                }
            }
        }

        int init_u = (int)u_cores.size(), min_bn = 999, conv_r = -1;
        for (const auto &u : u_cores) min_bn = min(min_bn, best_net(u));
        for (int r = 0; r < 80; ++r) {
            auto nxt = u_cores;
            bool ch = false;
            for (const auto &u : u_cores) if (u.born == r) {
                for (int ti = 0; ti < M; ++ti) for (int side = 0; side < 2; ++side) {
                    Profile z = (side == 0) ? merge_at_root(u, trees[ti]) : merge_at_root(trees[ti], u);
                    min_bn = min(min_bn, best_net(z));
                    assert(best_net(z) >= 0);
                    if (covers(t0, t1, z)) continue;
                    if (any_of(nxt.begin(), nxt.end(), [&](const auto &q) { return weaker(q, z); })) continue;
                    erase_if(nxt, [&](const auto &q) { return weaker(z, q); });
                    nxt.push_back({z, r + 1});
                    ch = true;
                }
            }
            if (!ch) { conv_r = r; break; }
            u_cores.swap(nxt);
        }
        assert(conv_r >= 0 && min_bn >= 0);
        cout << "K45_TIER " << tr << " init=" << init_u << " conv=" << conv_r
             << " final=" << u_cores.size() << " min_bn=" << min_bn << "\n";
    }
}

void check_caseB_complete(const vector<Profile> &trees, const vector<Profile> &t0, const vector<Profile> &t1) {
    vector<int> b4;
    for (int i = 0; i < (int)trees.size(); ++i)
        if (trees[i].v[1] == missing && trees[i].v[3] == missing && trees[i].v[5] == missing)
            b4.push_back(i);
    assert((b4 == vector<int>{239, 250, 264, 265}));

    struct State { int d10, d01, d11; Profile p_any, p_empL; int born; };
    array<vector<State>, 6> buckets;
    auto insert_state = [&](const State &st) {
        if (covers(t0, t1, st.p_empL)) return false;
        int b = delta_id(st.d10, st.d01, st.d11);
        auto &vec = buckets[b];
        for (const auto &q : vec)
            if (weaker(q.p_any, st.p_any) && weaker(q.p_empL, st.p_empL)) return false;
        erase_if(vec, [&](const State &q) {
            return weaker(st.p_any, q.p_any) && weaker(st.p_empL, q.p_empL);
        });
        vec.push_back(st);
        return true;
    };

    for (int i : b4) for (size_t j = 0; j < trees.size(); ++j) {
        State st{trees[i].t * (1 - trees[j].t), trees[j].t * (1 - trees[i].t),
                 trees[i].t + trees[j].t - trees[i].t * trees[j].t,
                 merge_at_root(trees[j], trees[i]),
                 merge_at_root(trees[j], restrict_root_empty(trees[i])), 0};
        clamp_pempL_cap(st.p_empL, -12, 4);
        insert_state(st);
    }
    int conv_r = -1;
    for (int r = 0; r < 150; ++r) {
        vector<State> todo;
        for (const auto &v : buckets) for (const auto &s : v) if (s.born == r) todo.push_back(s);
        if (todo.empty()) { conv_r = r; break; }
        for (const auto &c : todo) for (size_t ti = 0; ti < trees.size(); ++ti) {
            int b = c.d01 * trees[ti].t, bL = (c.d11 - c.d10) * trees[ti].t;
            State Z{c.d10 - b + bL, trees[ti].t * (1 - c.d01), c.d10 + trees[ti].t - b,
                    merge_at_root(trees[ti], c.p_any), merge_at_root(trees[ti], c.p_empL), r + 1};
            clamp_pempL_cap(Z.p_empL, -12, 4);
            insert_state(Z);
        }
    }
    Profile lf = leaf();
    int covB = 0, uncovB = 0, min_bn = 999, uncov_u0 = 0;
    for (const auto &v : buckets) for (const auto &c : v) for (int ti : b4) {
        int b = c.d01 * trees[ti].t, bL = (c.d11 - c.d10) * trees[ti].t;
        State Z{c.d10 - b + bL, trees[ti].t * (1 - c.d01), c.d10 + trees[ti].t - b,
                merge_at_root(trees[ti], c.p_any), merge_at_root(trees[ti], c.p_empL), 0};
        clamp_pempL_cap(Z.p_empL, -12, 4);
        if (covers(t0, t1, Z.p_empL)) { covB++; continue; }
        uncovB++;
        Profile T_any = merge_at_root(lf, Z.p_any), U = merge_at_root(lf, Z.p_empL);
        int t_U0 = max(0, 1 - Z.d11), diff = (1 - Z.d01) - t_U0;
        U.t = t_U0;
        for (int i = 0; i < S; ++i) if (U.v[i] > missing) U.v[i] += 5 * diff;
        for (int i = 0; i < W; ++i) if (T_any.v[2 * i + 1] > missing) {
            int val = T_any.v[2 * i + 1] + 5 * diff;
            U.v[2 * i] = max(U.v[2 * i], val);
            U.v[2 * i + 1] = max(U.v[2 * i + 1], val);
        }
        for (int i = S; i < N; ++i) if (U.v[i] > missing) U.v[i] += 10 * diff;
        if (T_any.v[N - 1] > missing) U.v[N - 1] = max(U.v[N - 1], T_any.v[N - 1] + 10 * diff);
        U.normalize();
        min_bn = min(min_bn, best_net(U));
        if (!covers(t0, t1, U)) uncov_u0++;
    }
    assert(conv_r == 76 && uncov_u0 == 0 && min_bn == 9);
    cout << "CASEB conv=" << conv_r << " cov=" << covB << " uncov=" << uncovB
         << " uncov_U0=" << uncov_u0 << " min_bn=" << min_bn << "\n";
}

} // namespace

int main() {
    build_rules();
    auto trees = find_tree_family();
    vector<Profile> t0, t1;
    for (const auto &tr : trees) (tr.t == 0 ? t0 : t1).push_back(tr);

    check_l1_l2(trees);
    check_l3_l4(trees, t0, t1);
    check_r3_3_shifted(trees, t0, t1);
    check_case1_complete(trees, t0, t1);
    check_k3_complete(trees);
    check_k45_complete(trees, t0, t1);
    check_caseB_complete(trees, t0, t1);
    return 0;
}
