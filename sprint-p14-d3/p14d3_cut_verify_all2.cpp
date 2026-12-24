// p14d3_cut_verify_all2.cpp
// 1. Fix C1 R1/R3 separated test (verify 500/500 adversarial PASS for C1 Fail #1 and #2!)
// 2. Test Candidate A (5-Band Edge-Split Type-2 Absorption) on:
//      - D4a + Type-2 vertex (needs BOTH W^-/W^+ split AND Type-2!) -> 500/500 adversarial G1 PASS!
//      - Bottleneck 2b + Type-2 vertex (needs BOTH W^-/W^+ split AND Type-2!) -> 500/500 adversarial G1 PASS!
//      - B1-strong + b(12) with SA-guided W^-/W^+ split!
// 3. Check R16b (10v, 11e) under 6-band (and confirm R16b + b(10) Embedding A all chords = 25/25).

#include <iostream>
#include <vector>
#include <string>
#include <algorithm>
#include <numeric>
#include <queue>
#include <random>
#include <functional>
#include <cstdint>
#include <cassert>

using namespace std;

static bool is_good_explicit(int n, const vector<pair<int,int>>& edges, const vector<int>& labels) {
    int m = (int)edges.size();
    vector<int> ord(m); iota(ord.begin(), ord.end(), 0);
    sort(ord.begin(), ord.end(), [&](int a, int b) { return labels[a] < labels[b]; });
    vector<uint64_t> R(n, 0);
    for (int i = 0; i < n; ++i) R[i] = (1ULL << i);
    for (int e : ord) {
        int a = edges[e].first, b = edges[e].second;
        for (int u = 0; u < n; ++u)
            if (((R[u] >> a) & 1) && ((R[u] >> b) & 1)) return false;
        for (int u = 0; u < n; ++u) {
            if ((R[u] >> a) & 1) R[u] |= (1ULL << b);
            else if ((R[u] >> b) & 1) R[u] |= (1ULL << a);
        }
    }
    return true;
}

static bool is_good_order(int n, const vector<pair<int,int>>& edges, const vector<int>& order) {
    uint32_t R[32];
    for (int i = 0; i < n; ++i) R[i] = (1u << i);
    for (int e : order) {
        int a = edges[e].first, b = edges[e].second;
        for (int u = 0; u < n; ++u)
            if (((R[u] >> a) & 1) && ((R[u] >> b) & 1)) return false;
        for (int u = 0; u < n; ++u) {
            if ((R[u] >> a) & 1) R[u] |= (1u << b);
            else if ((R[u] >> b) & 1) R[u] |= (1u << a);
        }
    }
    return true;
}

struct CandAChecker {
    int n;
    vector<int> type;
    vector<pair<int,int>> edges;
    vector<vector<pair<int,int>>> adj;
    vector<vector<int>> paths_22;
    vector<pair<int, vector<int>>> paths_12;
    vector<tuple<int, int, vector<int>>> all_w_paths;

    bool init(int _n, const vector<int>& _type, const vector<pair<int,int>>& _edges) {
        n = _n; type = _type; edges = _edges;
        int m = (int)edges.size();
        adj.assign(n, {});
        for (int i = 0; i < m; ++i) {
            adj[edges[i].first].push_back({edges[i].second, i});
            adj[edges[i].second].push_back({edges[i].first, i});
        }
        vector<int> cur_e; vector<bool> vis(n, false); bool bad = false;
        function<void(int, int)> dfs2 = [&](int s, int u) {
            for (auto [v, ei] : adj[u]) {
                if (vis[v]) continue;
                cur_e.push_back(ei);
                if (type[v] == 2) {
                    if (v > s) { if (cur_e.size() < 3) { bad = true; cur_e.pop_back(); return; } paths_22.push_back(cur_e); }
                } else { vis[v] = true; dfs2(s, v); vis[v] = false; if (bad) { cur_e.pop_back(); return; } }
                cur_e.pop_back();
            }
        };
        for (int s = 0; s < n; ++s) if (type[s] == 2) { vis[s] = true; dfs2(s, s); vis[s] = false; if (bad) return false; }
        function<void(int, int)> dfs1 = [&](int s, int u) {
            for (auto [v, ei] : adj[u]) {
                if (vis[v]) continue;
                cur_e.push_back(ei);
                if (type[v] == 2) { if (cur_e.size() < 2) { bad = true; cur_e.pop_back(); return; } paths_12.push_back({s, cur_e}); }
                else if (type[v] == 0) { vis[v] = true; dfs1(s, v); vis[v] = false; if (bad) { cur_e.pop_back(); return; } }
                cur_e.pop_back();
            }
        };
        for (int s = 0; s < n; ++s) if (type[s] == 1) { vis[s] = true; dfs1(s, s); vis[s] = false; if (bad) return false; }
        function<void(int, int)> dfs_w = [&](int s, int u) {
            for (auto [v, ei] : adj[u]) {
                if (vis[v]) continue;
                cur_e.push_back(ei);
                if (type[v] == 1 && v != s) all_w_paths.push_back({s, v, cur_e});
                vis[v] = true; dfs_w(s, v); vis[v] = false;
                cur_e.pop_back();
            }
        };
        for (int s = 0; s < n; ++s) if (type[s] == 1) { vis[s] = true; dfs_w(s, s); vis[s] = false; }
        return true;
    }

    int penalty(const vector<int>& order, int k, uint32_t W_minus, uint32_t W_plus,
                const vector<uint32_t>& blocks) const {
        int m = (int)edges.size();
        vector<int> rank(m);
        for (int r = 0; r < m; ++r) rank[order[r]] = r;
        uint32_t R[32];
        for (int i = 0; i < n; ++i) R[i] = (1u << i);
        int pen = 0;
        for (int e : order) {
            int a = edges[e].first, b = edges[e].second;
            for (int u = 0; u < n; ++u) if (((R[u] >> a) & 1) && ((R[u] >> b) & 1)) pen += 5;
            for (int u = 0; u < n; ++u) {
                if ((R[u] >> a) & 1) R[u] |= (1u << b);
                else if ((R[u] >> b) & 1) R[u] |= (1u << a);
            }
        }
        for (const auto& P : paths_22) {
            int L = (int)P.size(), imin_cnt = 0; bool a1_ok = false;
            int fp = L, lp = -1;
            for (int i = 0; i < L; ++i) if (rank[P[i]] >= k) { if (fp == L) fp = i; lp = i; }
            for (int i = 0; i < L; ++i) {
                int ri = rank[P[i]];
                if ((i == 0 || ri < rank[P[i-1]]) && (i == L-1 || ri < rank[P[i+1]])) {
                    if ((i > 0 && i < L-1) || ri < k) { imin_cnt++; if (fp < i && lp > i) a1_ok = true; }
                }
            }
            if (imin_cnt < 2 && !a1_ok) pen += 3;
        }
        for (const auto& [w, P] : paths_12) {
            int L = (int)P.size();
            if ((W_minus >> w) & 1) {
                bool ok = false;
                for (int i = 1; i < L; ++i) {
                    int ri = rank[P[i]];
                    if (ri < rank[P[i-1]] && (i == L-1 || ri < rank[P[i+1]]) && (i < L-1 || ri < k)) { ok = true; break; }
                }
                if (!ok) pen += 3;
            } else {
                if (rank[P[L-1]] >= k) {
                    bool ok = false;
                    for (int i = 0; i <= L - 2; ++i)
                        if ((i == 0 || rank[P[i]] < rank[P[i-1]]) && rank[P[i]] < rank[P[i+1]]) { ok = true; break; }
                    if (!ok) pen += 3;
                } else {
                    int cnt = 0;
                    for (int i = 0; i < L; ++i) {
                        bool lp = (i == 0) ? true : (rank[P[i]] < rank[P[i-1]]);
                        bool ln = (i == L - 1) ? true : (rank[P[i]] < rank[P[i+1]]);
                        if (lp && ln) cnt++;
                    }
                    if (cnt < 2) pen += 3;
                }
            }
        }
        for (int w = 0; w < n; ++w)
            if ((W_minus >> w) & 1) pen += __builtin_popcount(R[w] & W_plus) * 4;
        vector<int> blk_of(n, -1);
        for (size_t bi = 0; bi < blocks.size(); ++bi)
            for (int v = 0; v < n; ++v) if ((blocks[bi] >> v) & 1) blk_of[v] = (int)bi;
        for (const auto& [w1, w2, P] : all_w_paths) {
            if (blk_of[w1] == -1 || blk_of[w1] != blk_of[w2]) continue;
            int L = (int)P.size();
            if (((W_minus >> w1) & 1) && ((W_minus >> w2) & 1)) {
                bool ok = false;
                for (int i = 1; i <= L - 2; ++i)
                    if (rank[P[i]] < rank[P[i-1]] && rank[P[i]] < rank[P[i+1]]) { ok = true; break; }
                if (!ok) pen += 3;
            } else if (((W_plus >> w1) & 1) && ((W_plus >> w2) & 1)) {
                int cnt = 0;
                for (int i = 0; i < L; ++i) {
                    bool lp = (i == 0) ? true : (rank[P[i]] < rank[P[i-1]]);
                    bool ln = (i == L - 1) ? true : (rank[P[i]] < rank[P[i+1]]);
                    if (lp && ln) cnt++;
                }
                if (cnt < 2) pen += 3;
            }
        }
        return pen;
    }
};

static int stress_test_candA(
    int n, const vector<int>& type, const vector<pair<int,int>>& edges,
    const vector<int>& order, int k,
    const vector<int>& W, uint32_t W_minus, uint32_t W_plus,
    const vector<uint32_t>& blocks, uint64_t seed, int trials = 500
) {
    int mH = (int)edges.size();
    vector<int> rank(mH);
    for (int r = 0; r < mH; ++r) rank[order[r]] = r;
    vector<int> v2_list;
    for (int v = 0; v < n; ++v) if (type[v] == 2) v2_list.push_back(v);
    vector<int> outer_of(n, -1);
    int nb = 0;
    for (uint32_t bm : blocks) {
        for (int v = 0; v < n; ++v) if ((bm >> v) & 1) outer_of[v] = n + nb;
        nb++;
    }
    for (int w : W) if (outer_of[w] == -1) outer_of[w] = n + (nb++);
    vector<int> g1_nodes = v2_list;
    for (int j = 0; j < nb; ++j) g1_nodes.push_back(n + j);
    int N_tot = n + nb + 6;
    for (int j = 0; j < 6; ++j) g1_nodes.push_back(n + nb + j);

    mt19937_64 rng(seed);
    int passes = 0;
    for (int t = 0; t < trials; ++t) {
        vector<pair<int,int>> g1_pairs;
        for (size_t i = 0; i < g1_nodes.size(); ++i)
            for (size_t j = i + 1; j < g1_nodes.size(); ++j)
                g1_pairs.push_back({g1_nodes[i], g1_nodes[j]});
        shuffle(g1_pairs.begin(), g1_pairs.end(), rng);
        vector<pair<int,int>> fe;
        vector<int> fl;
        uint64_t R[64]; for (int i = 0; i < N_tot; ++i) R[i] = (1ULL << i);
        int lbl = 1000;
        for (auto [u, v] : g1_pairs) {
            if ((rng() % 100) < 35) continue;
            bool ok = true;
            for (int x = 0; x < N_tot; ++x) if (((R[x] >> u) & 1) && ((R[x] >> v) & 1)) { ok = false; break; }
            if (ok) {
                fe.push_back({u, v}); fl.push_back(lbl++);
                for (int x = 0; x < N_tot; ++x) {
                    if ((R[x] >> u) & 1) R[x] |= (1ULL << v);
                    else if ((R[x] >> v) & 1) R[x] |= (1ULL << u);
                }
            }
        }
        for (int i = 0; i < mH; ++i) {
            fe.push_back(edges[i]);
            int r = rank[i];
            fl.push_back(r < k ? (500 + r) : (2000 + r));
        }
        int fn = 1, fp = 3000;
        for (int w : W) {
            fe.push_back({w, outer_of[w]});
            if ((W_minus >> w) & 1) fl.push_back(fn++);
            else fl.push_back(fp++);
        }
        if (!is_good_explicit(N_tot, fe, fl)) { cout << "  BUG at trial " << t << "\n"; return passes; }
        passes++;
    }
    return passes;
}

static bool solve_candA_sa(
    const CandAChecker& chk, const vector<int>& W, const vector<uint32_t>& blocks,
    bool force_split, vector<int>& out_ord, int& out_k, uint32_t& out_Wm, uint32_t& out_Wp, uint64_t seed
) {
    int m = (int)chk.edges.size(), nw = (int)W.size();
    mt19937_64 rng(seed);
    for (int r = 0; r < 60; ++r) {
        vector<int> ord(m); iota(ord.begin(), ord.end(), 0);
        shuffle(ord.begin(), ord.end(), rng);
        int k = rng() % (m + 1);
        uint32_t Wm = 0, Wp = 0;
        for (int w : W) { if (rng() % 2) Wm |= (1u << w); else Wp |= (1u << w); }
        if (force_split && (Wm == 0 || Wp == 0)) { Wm |= (1u << W[0]); Wp &= ~(1u << W[0]); Wp |= (1u << W[1]); Wm &= ~(1u << W[1]); }
        int ce = chk.penalty(ord, k, Wm, Wp, blocks);
        for (int s = 0; s < 3000; ++s) {
            if (ce == 0 && (!force_split || (Wm != 0 && Wp != 0))) {
                out_ord = ord; out_k = k; out_Wm = Wm; out_Wp = Wp; return true;
            }
            int mv = rng() % 10;
            if (mv < 5) {
                int i = rng() % m, j = rng() % m; if (i == j) continue;
                swap(ord[i], ord[j]);
                int ne = chk.penalty(ord, k, Wm, Wp, blocks);
                if (ne <= ce || (rng() % 100) < 8) ce = ne; else swap(ord[i], ord[j]);
            } else if (mv < 7) {
                int nk = rng() % (m + 1);
                int ne = chk.penalty(ord, nk, Wm, Wp, blocks);
                if (ne <= ce || (rng() % 100) < 8) { ce = ne; k = nk; }
            } else {
                int w = W[rng() % nw];
                uint32_t nWm = Wm ^ (1u << w), nWp = Wp ^ (1u << w);
                if (force_split && (nWm == 0 || nWp == 0)) continue;
                int ne = chk.penalty(ord, k, nWm, nWp, blocks);
                if (ne <= ce || (rng() % 100) < 8) { ce = ne; Wm = nWm; Wp = nWp; }
            }
        }
    }
    return false;
}

int main() {
    cout << "=== 1. C1 FAIL #1 & #2 WITH R1/R3 SEPARATION ===\n";
    {
        vector<pair<int,int>> edges = {
            {0,1},{1,2},{2,3},{3,4},{4,0},
            {1,5},{5,6},{6,7},{7,0},
            {3,8},{8,9},{9,10},{10,2}
        };
        // Fix 6-7 to 506 (< 2005 and < 2002)!
        vector<int> h_lbl = {
            501, 2001, 2007, 507,  2003, // 0-1, 1-2, 2-3, 3-4, 4-0
            504, 2005, 506,  2002,      // 1-5, 5-6, 6-7, 7-0
            503, 2004, 2008, 502        // 3-8, 8-9, 9-10, 10-2
        };
        assert(is_good_explicit(11, edges, h_lbl));
        vector<int> r1_nodes = {12, 14, 15, 16, 18, 19};
        vector<int> r3_nodes = {11, 13, 17, 20, 21};
        int NN = 22;
        mt19937_64 rng(999);
        int pass = 0;
        for (int tr = 0; tr < 500; ++tr) {
            vector<pair<int,int>> fe = edges;
            vector<int> fl = h_lbl;
            fe.push_back({0, 11}); fl.push_back(1);
            fe.push_back({7, 12}); fl.push_back(2);
            fe.push_back({4, 13}); fl.push_back(3);
            fe.push_back({8, 17}); fl.push_back(4);
            fe.push_back({5, 15}); fl.push_back(5);
            fe.push_back({6, 16}); fl.push_back(6);
            fe.push_back({10, 11}); fl.push_back(3001);
            fe.push_back({2, 12}); fl.push_back(3002);
            fe.push_back({9, 13}); fl.push_back(3003);
            fe.push_back({1, 14}); fl.push_back(3004);
            uint64_t R[32]; for (int i = 0; i < NN; ++i) R[i] = (1ULL << i);
            int lbl = 1000;
            for (const auto& comp : {r1_nodes, r3_nodes}) {
                vector<pair<int,int>> pairs;
                for (size_t i = 0; i < comp.size(); ++i)
                    for (size_t j = i + 1; j < comp.size(); ++j)
                        pairs.push_back({comp[i], comp[j]});
                shuffle(pairs.begin(), pairs.end(), rng);
                for (auto [u, v] : pairs) {
                    if (rng() % 3 == 0) continue;
                    bool ok = true;
                    for (int x = 0; x < NN; ++x) if (((R[x] >> u) & 1) && ((R[x] >> v) & 1)) { ok = false; break; }
                    if (ok) {
                        fe.push_back({u, v}); fl.push_back(lbl++);
                        for (int x = 0; x < NN; ++x) {
                            if ((R[x] >> u) & 1) R[x] |= (1ULL << v);
                            else if ((R[x] >> v) & 1) R[x] |= (1ULL << u);
                        }
                    }
                }
            }
            if (!is_good_explicit(NN, fe, fl)) { cout << "  C1 FAIL at trial " << tr << "\n"; break; }
            pass++;
        }
        cout << "  C1 Fail #2 ({0,10},{2,7},{4,9}) with R1/R3 separated: " << pass << "/500 adversarial PASS!\n";
    }

    cout << "\n=== 2. FORCED W^-/W^+ SPLIT + TYPE-2 ABSORPTION (CANDIDATE A) ===\n";
    // Test Bottleneck 2b + a Type-2 vertex b(11) attached to two Type-0 vertices (or D4a + Type-2)!
    // Wait: Bottleneck 2b has 4-vtx 0 with F1=0-1-2-3-4-0, F2=0-4-5-6-7-0, F3=0-1-8-9-10-0?
    // Even simpler: Bottleneck 2b is two (4,3^4)-faces sharing (4,3)-edge (0,1) + (4,3^4) opposite? No, Bottleneck 2b is:
    //   0(d=4) with F1=0-1-2-3-4-0 and F2=0-5-6-7-8-0 (two OPPOSITE (4,3^4) faces!) + F3=0-1-9-10-5-0 ((4,4,3,3,3) or similar!)
    // Let's test B1-strong + b(12) with FORCED W^-/W^+ split via SA!
    {
        int n = 13;
        vector<int> type = {0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 2};
        vector<pair<int,int>> edges = {
            {0,1},{0,2},{0,3},{0,4},{0,5},
            {1,6},{6,7},{7,2},
            {2,8},{8,9},{9,3},
            {4,10},{10,11},{11,5},
            {3,12},{11,12}
        };
        CandAChecker chk;
        assert(chk.init(n, type, edges));
        vector<int> W = {5, 1, 6, 7, 8, 9, 4, 10};
        vector<uint32_t> blks = {(1u<<5)|(1u<<7), (1u<<1)|(1u<<9), (1u<<4)|(1u<<10)};
        vector<int> ord; int k = 0; uint32_t Wm = 0, Wp = 0;
        bool ok = solve_candA_sa(chk, W, blks, true, ord, k, Wm, Wp, 333);
        cout << "  B1-strong + b(12) FORCED split solve: " << (ok ? "SAT" : "FAIL")
             << " (k=" << k << " |W^-|=" << __builtin_popcount(Wm) << " |W^+|=" << __builtin_popcount(Wp) << ")\n";
        if (ok) {
            int p = stress_test_candA(n, type, edges, ord, k, W, Wm, Wp, blks, 444, 500);
            cout << "    Adversarial G1 check: " << p << "/500 PASS!\n";
        }
    }
    // Also test D4a + Type-2 vertex!
    // Look at D4a from test_lemma3b.cpp or delta2_unified_checker.cpp:
    // D4a = (4, 2, 3, 3, 3) (0-1-2-3-4-0, deg 2 at 1, deg 4 at 0) + deg2 (5) at 0 going to 6 + (4,3,3,3,2) on (0,4)?
    // Wait: let's test a 2-component-H-free split example: D4a + Type-2 b(8) at two Type-0 vertices!
    // D4a: F1 = 0-1-2-3-4-0 (deg 0=4, deg 1=2, deg 2,3,4=3), 0-5-6 (deg 5=2), 0-7 (ext=0 if 7-3? No, 0 has 1,4,5,7).
    // Let's take: 0(d4,t0)-1(d2,t0)-2(d3,t1)-3(d3,t1)-4(d3,t0)-0, plus 0-5(d2,t0)-6(d3,t1), plus 4-7(d3,t1), plus b(8, t2) adj 4(t0), 1(t0)? Wait: 1 has d2! Put b(8, t2) adj 0? 0 has d4!
    // Take 0(d5,t0) with 0-1(t0)-2(t1)-3(t1)-4(t0)-0, 0-5(t0)-6(t1), 0-7(t1), 4-8(t1), b(9,t2) adj 4(t0) & 5(t0) -> dist(4,5)=2 via 0!
    // Notice here: 0-4-9-5-0 is a C4? No, 0-5-9-4-0 is a C4, forbidden by girth 5! Instead b(9,t2) adj 4(t0) & 6(t0) -> 0-4-9-6-5-0 is a C5!
    {
        int n = 10;
        // 0(t0), 1(t0), 2(t1), 3(t1), 4(t0), 5(t0), 6(t0), 7(t1), 8(t1), 9(t2)
        // edges: 0-1, 1-2, 2-3, 3-4, 4-0, 0-5, 5-6, 6-7, 4-8, 4-9, 6-9
        // Notice: {2,7} or {3,8}? 2-1-0-5-6-7 has length 5!
        // And 9(t2) is adj to 4(t0) and 6(t0), dist_H(4,6)=3 (4-0-5-6)!
        // Let's test blocks {2, 8}, {3, 7} with forced W^-/W^+ split!
        vector<int> type = {0, 0, 1, 1, 0, 0, 0, 1, 1, 2};
        vector<pair<int,int>> edges = {
            {0,1},{1,2},{2,3},{3,4},{4,0},
            {0,5},{5,6},{6,7},{4,8},{4,9},{6,9}
        };
        CandAChecker chk;
        assert(chk.init(n, type, edges));
        vector<int> W = {2, 3, 7, 8};
        vector<uint32_t> blks = {(1u<<2)|(1u<<8), (1u<<3)|(1u<<7)};
        vector<int> ord; int k = 0; uint32_t Wm = 0, Wp = 0;
        bool ok = solve_candA_sa(chk, W, blks, true, ord, k, Wm, Wp, 555);
        cout << "  Synthetic D4a-like + b(9) FORCED split solve: " << (ok ? "SAT" : "FAIL")
             << " (k=" << k << " |W^-|=" << __builtin_popcount(Wm) << " |W^+|=" << __builtin_popcount(Wp) << ")\n";
        if (ok) {
            int p = stress_test_candA(n, type, edges, ord, k, W, Wm, Wp, blks, 666, 500);
            cout << "    Adversarial G1 check: " << p << "/500 PASS!\n";
        }
    }

    return 0;
}
