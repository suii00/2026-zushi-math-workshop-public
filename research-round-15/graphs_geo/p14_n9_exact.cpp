#include <iostream>
#include <vector>
#include <algorithm>
#include <set>
#include <numeric>
#include <functional>
#include <cstdint>
#include <string>
using namespace std;

struct Edge { int u, v; };

// Exact good edge-labeling tester for a small graph (n=9, m=14):
// Use BFT Lemma 2.1: G is good iff there exists a linear ordering of E(G) such that every simple cycle has >= 2 local minima.
// Equivalent to: orienting every pair of adjacent edges (acyclic on L(G)) such that every cycle has >= 2 local minima.
// Wait: faster exact solver:
// 1. Find ALL simple cycles of G (first short cycles: length 4, 5, 6, ...).
// 2. Every 4-cycle (e0,e1,e2,e3) forces alternating adjacency comparisons:
//    Either (e0<e1, e2<e1, e2<e3, e0<e3) OR the reverse!
// 3. Backtrack on orienting adjacent edge pairs (there are sum_v C(deg(v), 2) pairs; for n=9, m=14, deg<=4, at most 9*6=54 pairs, actually ~35 pairs!),
//    maintaining transitivity (DAG closure on m=14 edges — just 14-bit bitmasks!) and checking all 4-cycles immediately, then all remaining cycles!
// Even cleaner: backtrack on the 4-cycle choices FIRST (instant propagation!), then orient remaining adjacent pairs while maintaining acyclicity on 14 edges and >=2 local minima on every cycle!

bool check_good_exact(int n, const vector<Edge>& edges, vector<int>& out_order) {
    int m = edges.size();
    // Build adjacency list of G with edge indices
    vector<vector<pair<int,int>>> adj(n);
    for (int i = 0; i < m; i++) {
        adj[edges[i].u].push_back({edges[i].v, i});
        adj[edges[i].v].push_back({edges[i].u, i});
    }
    // Enumerate ALL simple cycles (as edge index sequences)
    vector<vector<int>> cycles;
    vector<int> vis(n, 0), cur_e;
    function<void(int,int,int)> dfs_cyc = [&](int start, int u, int prev_e) {
        for (auto [v, ei] : adj[u]) {
            if (ei == prev_e) continue;
            if (v == start) {
                // Canonicalize cycle: start is smallest vertex, second vertex < last vertex
                if ((int)cur_e.size() >= 2) {
                    // check direction via first edge vs closing edge
                    int e_first = cur_e[0];
                    int v1 = (edges[e_first].u == start ? edges[e_first].v : edges[e_first].u);
                    if (v1 < u) {
                        auto c = cur_e;
                        c.push_back(ei);
                        cycles.push_back(c);
                    }
                }
            } else if (v > start && !vis[v]) {
                vis[v] = 1;
                cur_e.push_back(ei);
                dfs_cyc(start, v, ei);
                cur_e.pop_back();
                vis[v] = 0;
            }
        }
    };
    for (int s = 0; s < n; s++) {
        vis[s] = 1;
        dfs_cyc(s, s, -1);
        vis[s] = 0;
    }
    // Sort cycles by length ascending (4-cycles first!)
    sort(cycles.begin(), cycles.end(), [](const auto& a, const auto& b){ return a.size() < b.size(); });

    // List all unordered pairs of adjacent edges (line graph edges)
    vector<pair<int,int>> lg_edges;
    for (int v = 0; v < n; v++) {
        int d = adj[v].size();
        for (int i = 0; i < d; i++)
            for (int j = i+1; j < d; j++) {
                int e1 = adj[v][i].second, e2 = adj[v][j].second;
                if (e1 > e2) swap(e1, e2);
                lg_edges.push_back({e1, e2});
            }
    }
    sort(lg_edges.begin(), lg_edges.end());
    lg_edges.erase(unique(lg_edges.begin(), lg_edges.end()), lg_edges.end());

    // State: reach[e] = bitmask of edges f known to satisfy e < f (strictly)
    struct State {
        uint16_t reach[20];
    };
    auto add_rel = [&](State& st, int a, int b) -> bool {
        // Add a < b
        if (a == b || (st.reach[b] & (1 << a))) return false; // cycle in poset!
        if (st.reach[a] & (1 << b)) return true; // already known
        uint16_t up = st.reach[b] | (1 << b);
        for (int x = 0; x < m; x++) {
            if (x == a || (st.reach[x] & (1 << a))) {
                st.reach[x] |= up;
                if (st.reach[x] & (1 << x)) return false;
            }
        }
        return true;
    };

    // Propagate cycle constraints:
    // For each cycle C = (e_0, ..., e_{L-1}), an edge e_i CANNOT be a local min if prev < e_i or next < e_i.
    // Count how many edges CAN still be local min. If < 2 -> FAIL!
    // If == 2 -> BOTH of those 2 edges MUST be local minima (forcing 4 relations)!
    auto propagate = [&](State& st) -> bool {
        bool changed = true;
        while (changed) {
            changed = false;
            for (const auto& C : cycles) {
                int L = C.size();
                int can_cnt = 0;
                int can_idx[20];
                for (int i = 0; i < L; i++) {
                    int e = C[i], ep = C[(i+L-1)%L], en = C[(i+1)%L];
                    bool ruled_out = ((st.reach[ep] & (1<<e)) != 0) || ((st.reach[en] & (1<<e)) != 0);
                    if (!ruled_out) {
                        can_idx[can_cnt++] = i;
                    }
                }
                if (can_cnt < 2) return false;
                if (can_cnt == 2) {
                    for (int k = 0; k < 2; k++) {
                        int i = can_idx[k];
                        int e = C[i], ep = C[(i+L-1)%L], en = C[(i+1)%L];
                        if (!(st.reach[e] & (1<<ep))) {
                            if (!add_rel(st, e, ep)) return false;
                            changed = true;
                        }
                        if (!(st.reach[e] & (1<<en))) {
                            if (!add_rel(st, e, en)) return false;
                            changed = true;
                        }
                    }
                }
            }
        }
        return true;
    };

    function<bool(State)> solve = [&](State st) -> bool {
        if (!propagate(st)) return false;
        // Find an undecided adjacent edge pair (preferring one in shortest cycle!)
        int best_a = -1, best_b = -1;
        for (const auto& C : cycles) {
            int L = C.size();
            for (int i = 0; i < L; i++) {
                int a = C[i], b = C[(i+1)%L];
                if (!(st.reach[a] & (1<<b)) && !(st.reach[b] & (1<<a))) {
                    best_a = a; best_b = b;
                    break;
                }
            }
            if (best_a != -1) break;
        }
        if (best_a == -1) {
            for (auto [a, b] : lg_edges) {
                if (!(st.reach[a] & (1<<b)) && !(st.reach[b] & (1<<a))) {
                    best_a = a; best_b = b;
                    break;
                }
            }
        }
        if (best_a == -1) {
            // All adjacent pairs decided and poset is acyclic! Extract topological linear extension!
            vector<int> indeg(m, 0);
            for (int a = 0; a < m; a++)
                for (int b = 0; b < m; b++)
                    if (st.reach[a] & (1<<b)) indeg[b]++;
            vector<int> ord;
            vector<int> used(m, 0);
            for (int step = 0; step < m; step++) {
                int pick = -1;
                for (int a = 0; a < m; a++) if (!used[a] && indeg[a] == 0) { pick = a; break; }
                if (pick == -1) return false;
                used[pick] = 1;
                ord.push_back(pick);
                for (int b = 0; b < m; b++) if (st.reach[pick] & (1<<b)) indeg[b]--;
            }
            // Assign label[ord[rank]] = rank
            vector<int> lbl(m);
            for (int r = 0; r < m; r++) lbl[ord[r]] = r;
            // Verify EVERY cycle has >= 2 local minima
            for (const auto& C : cycles) {
                int L = C.size(), mins = 0;
                for (int i = 0; i < L; i++) {
                    int e = C[i], ep = C[(i+L-1)%L], en = C[(i+1)%L];
                    if (lbl[e] < lbl[ep] && lbl[e] < lbl[en]) mins++;
                }
                if (mins < 2) return false;
            }
            out_order = lbl;
            return true;
        }
        // Branch: best_a < best_b or best_b < best_a
        {
            State st1 = st;
            if (add_rel(st1, best_a, best_b) && solve(st1)) return true;
        }
        {
            State st2 = st;
            if (add_rel(st2, best_b, best_a) && solve(st2)) return true;
        }
        return false;
    };

    State init;
    for (int i = 0; i < 20; i++) init.reach[i] = 0;
    return solve(init);
}

int main() {
    vector<pair<string, vector<pair<int,int>>>> b_types = {
        {"P3", {{5,6},{6,7}}},
        {"2K2", {{5,6},{7,8}}},
        {"P4", {{5,6},{6,7},{7,8}}},
        {"K1,3", {{5,6},{5,7},{5,8}}},
        {"C4", {{5,6},{6,7},{7,8},{8,5}}}
    };
    vector<int> masks;
    for (int m = 0; m < 16; m++) if (__builtin_popcount(m) <= 2) masks.push_back(m);

    vector<vector<Edge>> valid_raw;
    for (auto &[bname, bedges] : b_types) {
        int need_bip = 10 - (int)bedges.size();
        int cnt_type = 0;
        for (int m0 : masks)
        for (int m1 : masks)
        for (int m2 : masks)
        for (int m3 : masks) {
            int bm[4] = {m0, m1, m2, m3};
            if (__builtin_popcount(m0)+__builtin_popcount(m1)+__builtin_popcount(m2)+__builtin_popcount(m3) != need_bip) continue;
            bool ok = true;
            for (auto [u,v] : bedges) if (bm[u-5] & bm[v-5]) { ok = false; break; }
            if (!ok) continue;
            int g[9] = {0};
            for (int a = 1; a <= 4; a++) { g[0] |= (1<<a); g[a] |= 1; }
            for (auto [u,v] : bedges) { g[u] |= (1<<v); g[v] |= (1<<u); }
            for (int i = 0; i < 4; i++)
                for (int a = 0; a < 4; a++) if (bm[i] & (1<<a)) {
                    g[5+i] |= (1<<(1+a));
                    g[1+a] |= (1<<(5+i));
                }
            for (int u = 0; u < 9 && ok; u++)
                for (int v = u+1; v < 9; v++)
                    if (__builtin_popcount(g[u] & g[v]) >= 3) { ok = false; break; }
            if (!ok) continue;
            for (int u = 0; u < 9 && ok; u++)
                for (int v = u+1; v < 9 && ok; v++)
                    if ((g[u] & (1<<v)) && (g[u] & g[v])) ok = false;
            if (!ok) continue;
            cnt_type++;
            vector<Edge> es;
            for (int u = 0; u < 9; u++)
                for (int v = u+1; v < 9; v++)
                    if (g[u] & (1<<v)) es.push_back({u,v});
            valid_raw.push_back(es);
        }
        cout << "B-type " << bname << ": " << cnt_type << " raw\n";
    }

    auto canon = [](const vector<Edge>& es) {
        int g[9] = {0};
        for (auto &e : es) { g[e.u] |= (1<<e.v); g[e.v] |= (1<<e.u); }
        vector<int> buckets[5];
        for (int i = 0; i < 9; i++) buckets[__builtin_popcount(g[i])].push_back(i);
        vector<int> ord;
        vector<pair<int,int>> ranges;
        for (int d = 0; d <= 4; d++) {
            int st = ord.size();
            for (int v : buckets[d]) ord.push_back(v);
            if ((int)ord.size() > st) ranges.push_back({st, (int)ord.size()});
        }
        uint64_t best = ~0ULL;
        function<void(int)> rec = [&](int ri) {
            if (ri == (int)ranges.size()) {
                uint64_t code = 0; int bit = 0;
                for (int i = 0; i < 9; i++)
                    for (int j = i+1; j < 9; j++) {
                        if (g[ord[i]] & (1<<ord[j])) code |= (1ULL << bit);
                        bit++;
                    }
                if (code < best) best = code;
                return;
            }
            auto [l, r] = ranges[ri];
            sort(ord.begin()+l, ord.begin()+r);
            do { rec(ri+1); } while (next_permutation(ord.begin()+l, ord.begin()+r));
        };
        rec(0);
        return best;
    };

    set<uint64_t> seen;
    vector<vector<Edge>> uniq;
    for (auto &es : valid_raw) {
        if (seen.insert(canon(es)).second) uniq.push_back(es);
    }
    cout << "UNIQUE non-isomorphic {C3,K2,3}-free (9v, 14e): " << uniq.size() << "\n";
    int good_cnt = 0;
    for (size_t i = 0; i < uniq.size(); i++) {
        vector<int> lbl;
        bool g = check_good_exact(9, uniq[i], lbl);
        cout << "Graph #" << i << ": " << (g ? "GOOD!!!" : "BAD") << "  edges=";
        for (size_t j = 0; j < uniq[i].size(); j++) {
            cout << uniq[i][j].u << uniq[i][j].v;
            if (g) cout << ":" << lbl[j];
            cout << " ";
        }
        cout << "\n";
        if (g) good_cnt++;
    }
    cout << "TOTAL GOOD (9v, 14e) = " << good_cnt << "\n";
    return 0;
}
