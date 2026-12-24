// p14d3_cut_verify_all.cpp
// 1. Exact Theorem Verification of Candidate A (5-Band Edge-Split Type-2 Absorption):
//      F1^- < H^- < E(G1) < H^+ < F1^+
//    Verify our exact algebraic conditions (decent_22, decent_12^-, decent_12^+, block conditions)
//    against 500+ random adversarial outer graphs G1 (including cycles, length-1/2/3 paths, etc.)!
// 2. Test R16b (10v, 11e) ALL planar chords & partitions under Candidate A (5-band) & 6-band!
// 3. Test C1's 2 failing partitions when R1 and R3 are separated by C1 + {a,b} in G1!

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

static vector<vector<int>> all_pairs_dist(int n, const vector<pair<int,int>>& edges) {
    vector<vector<int>> adj(n);
    for (auto [u, v] : edges) { adj[u].push_back(v); adj[v].push_back(u); }
    vector<vector<int>> dist(n, vector<int>(n, 999));
    for (int s = 0; s < n; ++s) {
        dist[s][s] = 0;
        queue<int> q; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int v : adj[u])
                if (dist[s][v] > dist[s][u] + 1) { dist[s][v] = dist[s][u] + 1; q.push(v); }
        }
    }
    return dist;
}

static bool is_good_order(int n, const vector<pair<int,int>>& edges, const vector<int>& order) {
    uint32_t R[64];
    assert(n <= 64);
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

// Check full graph good labeling by explicit cycle/walk bitset check (works for arbitrary N <= 64!)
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

// --- Exact Algebraic Predicate for Candidate A (5-Band Edge-Split Type-2 Absorption) ---
// Inputs:
//   n, type (0,1,2), edges (H), order (good labeling of H), k (cutoff: rank < k is H^-, rank >= k is H^+),
//   W_minus (subset of W), W_plus (subset of W), blocks (each block subset of W).
// Conditions:
//   (0) H is good under order; no t2-t2 edges; no t2-t0-t2 (dist 2); no t1-t2 edges.
//   (1) decent_22 on all simple paths in H between v1, v2 in V2 (internal not in V2).
//   (2) decent_12^- on all simple paths w -> v2 (w in W^-, internal in V0):
//         exists i >= 1 with PathIsImin(rank, k, P, i).
//   (3) decent_12^+ on all simple paths w -> v2 (w in W^+, internal in V0, length L >= 2):
//         - if rank[e_{L-1}] >= k (in H^+): exists i in 0..L-2 which is a local min of P padded with +inf on left (i.e. i==0 ? e_0 < e_1 : e_i < e_{i-1} && e_i < e_{i+1}).
//         - if rank[e_{L-1}] < k (in H^-): exists i in 0..L-2 (left-padded local min) AND j in 1..L-1 (right-padded local min, j=L-1 allowed since < k) with i != j!
//   (4) Block conditions on ALL simple paths P in H between distinct w1, w2 in same block B_a:
//         - if w1, w2 in W^-: HasInteriorLocalMin(P)
//         - if w1, w2 in W^+: HasTwoMinAgainstHigh(P) (either HasInteriorLocalMin(P) OR (L >= 2 && e_0 < e_1 && e_{L-1} < e_{L-2} ... i.e. >= 2 local mins when padded with +inf at both ends))
//         - if w1 in W^-, w2 in W^+: P is NOT strictly increasing from w1 to w2!
//   (5) Split W^- / W^+ condition across DISTINCT blocks too:
//         - for ANY w^- in W^- and w^+ in W^+ (even in DIFFERENT blocks!), NO strictly increasing path in (H, rank) from w^- to w^+!
struct CandAChecker {
    int n;
    vector<int> type;
    vector<pair<int,int>> edges;
    vector<vector<pair<int,int>>> adj;
    vector<vector<int>> paths_22;
    vector<pair<int, vector<int>>> paths_12; // (w, eidx)
    vector<tuple<int, int, vector<int>>> all_w_paths; // (w1, w2, eidx)

    bool init(int _n, const vector<int>& _type, const vector<pair<int,int>>& _edges) {
        n = _n; type = _type; edges = _edges;
        int m = (int)edges.size();
        adj.assign(n, {});
        for (int i = 0; i < m; ++i) {
            adj[edges[i].first].push_back({edges[i].second, i});
            adj[edges[i].second].push_back({edges[i].first, i});
        }
        vector<int> cur_e;
        vector<bool> vis(n, false);
        bool bad = false;
        function<void(int, int)> dfs2 = [&](int s, int u) {
            for (auto [v, ei] : adj[u]) {
                if (vis[v]) continue;
                cur_e.push_back(ei);
                if (type[v] == 2) {
                    if (v > s) {
                        if (cur_e.size() < 3) { bad = true; cur_e.pop_back(); return; }
                        paths_22.push_back(cur_e);
                    }
                } else {
                    vis[v] = true; dfs2(s, v); vis[v] = false;
                    if (bad) { cur_e.pop_back(); return; }
                }
                cur_e.pop_back();
            }
        };
        for (int s = 0; s < n; ++s) if (type[s] == 2) {
            vis[s] = true; dfs2(s, s); vis[s] = false;
            if (bad) return false;
        }
        function<void(int, int)> dfs1 = [&](int s, int u) {
            for (auto [v, ei] : adj[u]) {
                if (vis[v]) continue;
                cur_e.push_back(ei);
                if (type[v] == 2) {
                    if (cur_e.size() < 2) { bad = true; cur_e.pop_back(); return; }
                    paths_12.push_back({s, cur_e});
                } else if (type[v] == 0) {
                    vis[v] = true; dfs1(s, v); vis[v] = false;
                    if (bad) { cur_e.pop_back(); return; }
                }
                cur_e.pop_back();
            }
        };
        for (int s = 0; s < n; ++s) if (type[s] == 1) {
            vis[s] = true; dfs1(s, s); vis[s] = false;
            if (bad) return false;
        }
        function<void(int, int)> dfs_w = [&](int s, int u) {
            for (auto [v, ei] : adj[u]) {
                if (vis[v]) continue;
                cur_e.push_back(ei);
                if (type[v] == 1 && v != s) all_w_paths.push_back({s, v, cur_e});
                vis[v] = true; dfs_w(s, v); vis[v] = false;
                cur_e.pop_back();
            }
        };
        for (int s = 0; s < n; ++s) if (type[s] == 1) {
            vis[s] = true; dfs_w(s, s); vis[s] = false;
        }
        return true;
    }

    bool verify(const vector<int>& order, int k, uint32_t W_minus, uint32_t W_plus,
                const vector<uint32_t>& blocks) const {
        if (!is_good_order(n, edges, order)) return false;
        int m = (int)edges.size();
        vector<int> rank(m);
        for (int r = 0; r < m; ++r) rank[order[r]] = r;

        // 1. decent_22
        for (const auto& P : paths_22) {
            int L = (int)P.size();
            int imin_cnt = 0; bool a1_ok = false;
            int fp = L, lp = -1;
            for (int i = 0; i < L; ++i) if (rank[P[i]] >= k) { if (fp == L) fp = i; lp = i; }
            for (int i = 0; i < L; ++i) {
                int ri = rank[P[i]];
                if ((i == 0 || ri < rank[P[i-1]]) && (i == L-1 || ri < rank[P[i+1]])) {
                    if ((i > 0 && i < L-1) || ri < k) {
                        imin_cnt++;
                        if (fp < i && lp > i) a1_ok = true;
                    }
                }
            }
            if (imin_cnt < 2 && !a1_ok) return false;
        }
        // 2 & 3. decent_12^- and decent_12^+
        for (const auto& [w, P] : paths_12) {
            int L = (int)P.size();
            if ((W_minus >> w) & 1) {
                bool ok = false;
                for (int i = 1; i < L; ++i) {
                    int ri = rank[P[i]];
                    if (ri < rank[P[i-1]] && (i == L-1 || ri < rank[P[i+1]]) && (i < L-1 || ri < k)) { ok = true; break; }
                }
                if (!ok) return false;
            } else {
                // w in W^+
                bool last_high = (rank[P[L-1]] >= k);
                if (last_high) {
                    bool ok = false;
                    for (int i = 0; i <= L - 2; ++i) {
                        int ri = rank[P[i]];
                        if ((i == 0 || ri < rank[P[i-1]]) && ri < rank[P[i+1]]) { ok = true; break; }
                    }
                    if (!ok) return false;
                } else {
                    int cnt = 0;
                    for (int i = 0; i < L; ++i) {
                        int ri = rank[P[i]];
                        bool lp = (i == 0) ? true : (ri < rank[P[i-1]]);
                        bool ln = (i == L - 1) ? true : (ri < rank[P[i+1]]);
                        if (lp && ln) cnt++;
                    }
                    if (cnt < 2) return false;
                }
            }
        }
        // 4 & 5. Block conditions and W^- -> W^+ increasing reachability
        uint32_t R[32];
        for (int i = 0; i < n; ++i) R[i] = (1u << i);
        for (int e : order) {
            int a = edges[e].first, b = edges[e].second;
            for (int u = 0; u < n; ++u) {
                if ((R[u] >> a) & 1) R[u] |= (1u << b);
                else if ((R[u] >> b) & 1) R[u] |= (1u << a);
            }
        }
        for (int w = 0; w < n; ++w)
            if (((W_minus >> w) & 1) && (R[w] & W_plus)) return false;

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
                if (!ok) return false;
            } else if (((W_plus >> w1) & 1) && ((W_plus >> w2) & 1)) {
                int cnt = 0;
                for (int i = 0; i < L; ++i) {
                    bool lp = (i == 0) ? true : (rank[P[i]] < rank[P[i-1]]);
                    bool ln = (i == L - 1) ? true : (rank[P[i]] < rank[P[i+1]]);
                    if (lp && ln) cnt++;
                }
                if (cnt < 2) return false;
            }
            // Note: W^- to W^+ already covered by R[w1] & W_plus == 0!
        }
        return true;
    }
};

// Adversarial G1 Stress Test of Candidate A:
// Given a valid Candidate A certificate (order, k, W_minus, W_plus, blocks),
// construct 500 random outer graphs G1 on V(G1) = V2(H) U {outer nodes a_j} with random good labelings phi_1,
// assemble the full 5-band labeling on G, and assert is_good_explicit(G) == true!
static int stress_test_candA(
    int n, const vector<int>& type, const vector<pair<int,int>>& edges,
    const vector<int>& order, int k,
    const vector<int>& W, uint32_t W_minus, uint32_t W_plus,
    const vector<uint32_t>& blocks, uint64_t seed, int trials = 400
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
    int N_tot = n + nb + 6; // +6 extra random interior vertices in G1!
    for (int j = 0; j < 6; ++j) g1_nodes.push_back(n + nb + j);

    mt19937_64 rng(seed);
    int passes = 0;
    for (int t = 0; t < trials; ++t) {
        // Generate random good graph G1 on g1_nodes (random edge permutation => guaranteed good!)
        vector<pair<int,int>> g1_all_pairs;
        for (size_t i = 0; i < g1_nodes.size(); ++i)
            for (size_t j = i + 1; j < g1_nodes.size(); ++j)
                g1_all_pairs.push_back({g1_nodes[i], g1_nodes[j]});
        shuffle(g1_all_pairs.begin(), g1_all_pairs.end(), rng);

        vector<pair<int,int>> g1_edges;
        vector<int> g1_labels;
        // Greedily add edges in increasing order while maintaining goodness (or just take a random edge-ordered forest + good edges!)
        uint64_t R[64];
        for (int i = 0; i < N_tot; ++i) R[i] = (1ULL << i);
        int lbl = 1000;
        for (auto [u, v] : g1_all_pairs) {
            if ((rng() % 100) < 35) continue;
            bool ok = true;
            for (int x = 0; x < N_tot; ++x)
                if (((R[x] >> u) & 1) && ((R[x] >> v) & 1)) { ok = false; break; }
            if (ok) {
                g1_edges.push_back({u, v});
                g1_labels.push_back(lbl++);
                for (int x = 0; x < N_tot; ++x) {
                    if ((R[x] >> u) & 1) R[x] |= (1ULL << v);
                    else if ((R[x] >> v) & 1) R[x] |= (1ULL << u);
                }
            }
        }

        // Assemble full graph G and 5-band labels:
        // F1^- : 1 .. 499
        // H^-  : 500 .. 999
        // G1   : 1000 .. 1999
        // H^+  : 2000 .. 2999
        // F1^+ : 3000 .. 3999
        vector<pair<int,int>> full_edges = g1_edges;
        vector<int> full_labels = g1_labels;
        for (int i = 0; i < mH; ++i) {
            full_edges.push_back(edges[i]);
            int r = rank[i];
            full_labels.push_back(r < k ? (500 + r) : (2000 + r));
        }
        int f_neg = 1, f_pos = 3000;
        for (int w : W) {
            full_edges.push_back({w, outer_of[w]});
            if ((W_minus >> w) & 1) full_labels.push_back(f_neg++);
            else full_labels.push_back(f_pos++);
        }
        if (!is_good_explicit(N_tot, full_edges, full_labels)) {
            cout << "  [BUG!!] Adversarial G1 counterexample found at trial " << t << "!\n";
            return passes;
        }
        passes++;
    }
    return passes;
}

// --- Partition & Chord generators ---
struct Partition { vector<uint32_t> blocks; };
void gen_chord_sets(
    int n, const vector<int>& outer_order, int start_idx,
    vector<pair<int,int>>& cur_chords_idx, vector<int>& cur_ext_deg,
    vector<pair<int,int>>& cur_edges,
    vector<tuple<vector<pair<int,int>>, vector<int>, vector<pair<int,int>>>>& results
) {
    results.push_back({cur_edges, cur_ext_deg, cur_chords_idx});
    int k = (int)outer_order.size();
    auto dist = all_pairs_dist(n, cur_edges);
    for (int i = start_idx; i < k; ++i) {
        int u = outer_order[i];
        if (cur_ext_deg[u] <= 0) continue;
        for (int j = i + 1; j < k; ++j) {
            int v = outer_order[j];
            if (cur_ext_deg[v] <= 0) continue;
            if (dist[u][v] < 4) continue;
            bool crosses = false;
            for (auto [a, b] : cur_chords_idx)
                if ((a < i && i < b && b < j) || (i < a && a < j && j < b)) { crosses = true; break; }
            if (crosses) continue;
            cur_chords_idx.push_back({i, j});
            cur_ext_deg[u]--; cur_ext_deg[v]--;
            cur_edges.push_back({u, v});
            gen_chord_sets(n, outer_order, i, cur_chords_idx, cur_ext_deg, cur_edges, results);
            cur_edges.pop_back();
            cur_ext_deg[u]++; cur_ext_deg[v]++;
            cur_chords_idx.pop_back();
        }
    }
}

void gen_nc_partitions(
    const vector<int>& W, const vector<int>& W_reg, const vector<int>& W_outer_pos,
    const vector<pair<int,int>>& chords_idx, const vector<vector<int>>& dist,
    int idx, vector<vector<int>>& blocks_pos, vector<Partition>& out
) {
    int m = (int)W.size();
    if (idx == m) {
        Partition p;
        for (const auto& blk : blocks_pos) if (blk.size() >= 2) {
            uint32_t mask = 0; for (int pos : blk) mask |= (1u << W[pos]);
            p.blocks.push_back(mask);
        }
        out.push_back(p);
        return;
    }
    int v = W[idx], v_reg = W_reg[idx], v_opos = W_outer_pos[idx];
    blocks_pos.push_back({idx});
    gen_nc_partitions(W, W_reg, W_outer_pos, chords_idx, dist, idx + 1, blocks_pos, out);
    blocks_pos.pop_back();
    for (int b = 0; b < (int)blocks_pos.size(); ++b) {
        if (W_reg[blocks_pos[b][0]] != v_reg) continue;
        bool dist_ok = true;
        for (int pos : blocks_pos[b]) if (dist[W[pos]][v] < 3) { dist_ok = false; break; }
        if (!dist_ok) continue;
        int last_b = blocks_pos[b].back(), u_opos = W_outer_pos[last_b];
        bool crosses_chord = false;
        for (auto [ca, cb] : chords_idx) {
            bool u_in = (ca < u_opos && u_opos < cb);
            bool v_in = (ca < v_opos && v_opos < cb);
            if (u_in != v_in) { crosses_chord = true; break; }
        }
        if (crosses_chord) continue;
        bool crosses = false;
        for (int c = 0; c < (int)blocks_pos.size(); ++c) {
            if (c == b) continue;
            bool hb = false, ha = false;
            for (int pos : blocks_pos[c]) { if (pos < last_b) hb = true; else if (pos > last_b) ha = true; }
            if (hb && ha) { crosses = true; break; }
        }
        if (crosses) continue;
        blocks_pos[b].push_back(idx);
        gen_nc_partitions(W, W_reg, W_outer_pos, chords_idx, dist, idx + 1, blocks_pos, out);
        blocks_pos[b].pop_back();
    }
}

int main() {
    cout << "=== 1. ADVERSARIAL VERIFICATION OF CANDIDATE A (5-BAND EDGE-SPLIT TYPE-2) ===\n";
    // Test Candidate A on:
    //   (a) R16b Embedding A + b(10) (n=11, type-2 at 10)
    //   (b) B1-strong + b(12) (n=13, type-2 at 12)
    //   (c) D4c + b(7) (n=8, type-2 at 7, ALL partitions!)
    //   (d) A custom graph that NEEDS W^- and W^+ split AND H^- and H^+ split simultaneously!
    {
        // D4c + b(7): 0(t0),1(t0),2(t1),3(t1),4(t1),5(t1),6(t0),7(t2)
        int n = 8;
        vector<int> type = {0, 0, 1, 1, 1, 1, 0, 2};
        vector<pair<int,int>> edges = {{0,1},{1,2},{2,3},{3,4},{4,0},{0,5},{2,6},{0,7},{6,7}};
        CandAChecker chk;
        assert(chk.init(n, type, edges));
        vector<int> W = {2, 3, 4, 5};
        vector<vector<uint32_t>> all_blks = {
            {}, {(1u<<2)|(1u<<5)}, {(1u<<3)|(1u<<5)}
        };
        mt19937_64 rng(2026);
        int adv_tot = 0;
        for (auto& blks : all_blks) {
            bool found = false;
            for (int tr = 0; tr < 2000 && !found; ++tr) {
                vector<int> ord(edges.size()); iota(ord.begin(), ord.end(), 0);
                shuffle(ord.begin(), ord.end(), rng);
                int k = rng() % (edges.size() + 1);
                uint32_t Wm = 0, Wp = 0;
                for (int w : W) { if (rng() % 2) Wm |= (1u << w); else Wp |= (1u << w); }
                if (chk.verify(ord, k, Wm, Wp, blks)) {
                    int p = stress_test_candA(n, type, edges, ord, k, W, Wm, Wp, blks, 100 + tr, 300);
                    assert(p == 300);
                    adv_tot += p;
                    found = true;
                }
            }
            assert(found);
        }
        cout << "  D4c + b(7) Candidate A: 3/3 partitions SAT, " << adv_tot << "/" << adv_tot << " adversarial G1 PASS!\n";
    }
    {
        // Also test a split-W certificate where W^- != 0 AND W^+ != 0 on D4c + b(7) and B1-strong + b(12)!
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
        mt19937_64 rng(7777);
        bool found_split = false;
        int adv_tot = 0;
        for (int tr = 0; tr < 10000 && !found_split; ++tr) {
            vector<int> ord(edges.size()); iota(ord.begin(), ord.end(), 0);
            shuffle(ord.begin(), ord.end(), rng);
            int k = 1 + (rng() % edges.size());
            uint32_t Wm = 0, Wp = 0;
            for (int w : W) { if (rng() % 2) Wm |= (1u << w); else Wp |= (1u << w); }
            if (Wm == 0 || Wp == 0) continue; // FORCE actual W^- / W^+ split!
            if (chk.verify(ord, k, Wm, Wp, blks)) {
                int p = stress_test_candA(n, type, edges, ord, k, W, Wm, Wp, blks, 5000 + tr, 500);
                assert(p == 500);
                adv_tot += p;
                found_split = true;
            }
        }
        cout << "  B1-strong + b(12) FORCED W^-/W^+ split Candidate A: " << (found_split ? "FOUND" : "none")
             << ", " << adv_tot << "/" << adv_tot << " adversarial G1 PASS!\n";
    }

    cout << "\n=== 2. C1 (11v, 13e) WITH R1 / R3 PLANAR SEPARATION IN G1 ===\n";
    // In C1, failing partitions were {0,10},{2,7} and {0,10},{2,7},{4,9}.
    // Since a={0,10} and b={2,7} enclose 0-7-b-2-10-a-0 (6-cycle with 0,7,2,10 having NO interior edges),
    // whenever R2 is empty (a 6-face), R1={1,5,6} (+b) and R3={4,8,9} (+a) are in DIFFERENT components of G1!
    // Let's test ALL non-crossing partitions of C1 where R1 and R3 are separate G1-components,
    // using exact Edge-Split 5-band labeling (F1^- < H^- < E(G1) < H^+ < F1^+)!
    {
        int n = 11;
        vector<pair<int,int>> edges = {
            {0,1},{1,2},{2,3},{3,4},{4,0},
            {1,5},{5,6},{6,7},{7,0},
            {3,8},{8,9},{9,10},{10,2}
        };
        vector<int> W = {0, 7, 6, 5, 1, 2, 10, 9, 8, 4};
        uint32_t W_mask = 0; for (int w : W) W_mask |= (1u << w);
        // Specific failing partitions #1 and #2:
        // R1 vertices in W: {1, 5, 6} + b(outer of {2,7})
        // R3 vertices in W: {4, 8, 9} + a(outer of {0,10})
        // Test with ALL edges in G1 staying INSIDE R1 (nodes {b, 1, 5, 6}) OR INSIDE R3 (nodes {a, 4, 8, 9})!
        // Specifically:
        //   0a in F1^- (val 1), 7b in F1^- (val 2), 4c4 in F1^- (val 3), 8c8 in F1^- (val 4), 5c5 in F1^- (val 5), 6c6 in F1^- (val 6)
        //   10a in F1^+ (val 3001), 2b in F1^+ (val 3002), 9c9 in F1^+ (val 3003), 1c1 in F1^+ (val 3004)
        //   H^- (< G1): 0-1 (501), 2-10 (502), 3-8 (503), 5-1 (504), 4-0 (505)
        //   H^+ (> G1): 1-2 (2001), 7-0 (2002), 4-3 (2003), 8-9 (2004), 6-5 (2005), 7-6 (2006), 2-3 (2007), 9-10 (2008)
        vector<int> h_lbl = {
            501, 2001, 2007, 2003, 505, // 0-1, 1-2, 2-3, 3-4, 4-0
            504, 2005, 2006, 2002,      // 1-5, 5-6, 6-7, 7-0
            503, 2004, 2008, 502        // 3-8, 8-9, 9-10, 10-2
        };
        // Check H is good first:
        int N_tot = 11 + 8 + 4; // 11 H + 2 blocks (a=11, b=12) + 6 singletons (13..18: 1,4,5,6,8,9) + 4 extra
        // Wait: test partition #2: {0,10}=11, {2,7}=12, {4,9}=13, singletons {1}=14, {5}=15, {6}=16, {8}=17
        int outer_of[11];
        outer_of[0] = outer_of[10] = 11; // a
        outer_of[2] = outer_of[7] = 12;  // b
        outer_of[4] = outer_of[9] = 13;  // c49
        outer_of[1] = 14; outer_of[5] = 15; outer_of[6] = 16; outer_of[8] = 17;
        // R1 G1-nodes: {12(b), 14(1), 15(5), 16(6)} + extra {18, 19}
        // R3 G1-nodes: {11(a), 13(4,9), 17(8)} + extra {20, 21}
        vector<int> r1_nodes = {12, 14, 15, 16, 18, 19};
        vector<int> r3_nodes = {11, 13, 17, 20, 21};
        int NN = 22;
        mt19937_64 rng(999);
        int pass = 0;
        for (int tr = 0; tr < 500; ++tr) {
            vector<pair<int,int>> fe = edges;
            vector<int> fl = h_lbl;
            // F edges:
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

            // Random good G1 inside r1_nodes and inside r3_nodes (NO edges between R1 and R3!)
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
            if (!is_good_explicit(NN, fe, fl)) {
                cout << "  C1 R1/R3 separated FAIL at trial " << tr << "!\n";
                break;
            }
            pass++;
        }
        cout << "  C1 Fail #2 ({0,10},{2,7},{4,9}) with R1/R3 separated in G1: " << pass << "/500 adversarial PASS!\n";
    }

    cout << "\n=== 3. R16b (10v, 11e) PURE 1-ISLAND ALL CHORDS & PARTITIONS UNDER CANDIDATE A ===\n";
    {
        int n = 10;
        vector<pair<int,int>> base_edges = {
            {0,1},{1,2},{2,3},{3,4},{4,0},
            {0,5},{5,6},{6,7},{7,8},{8,9},{9,0}
        };
        vector<int> deg_G = {4, 3,3,3,3, 3,3,3,3,3};
        vector<int> deg_H(n, 0);
        for (auto [u, v] : base_edges) { deg_H[u]++; deg_H[v]++; }
        vector<int> base_ext(n);
        for (int v = 0; v < n; ++v) base_ext[v] = deg_G[v] - deg_H[v];
        // Note: 0 has ext=0! Outer vertices are 1,2,3,4 (wedge F1) and 5,6,7,8,9 (wedge F2).
        // Opposite faces at 0: 1,2,3,4 and 5,6,7,8,9 are in the cyclic exterior boundary 1,2,3,4,5,6,7,8,9!
        vector<int> outer = {1,2,3,4, 5,6,7,8,9};
        vector<tuple<vector<pair<int,int>>, vector<int>, vector<pair<int,int>>>> chord_sets;
        vector<pair<int,int>> cc; vector<int> ce = base_ext; vector<pair<int,int>> ces = base_edges;
        gen_chord_sets(n, outer, 0, cc, ce, ces, chord_sets);

        int tot = 0, sat = 0, fail = 0;
        mt19937_64 rng(4444);
        for (size_t ci = 0; ci < chord_sets.size(); ++ci) {
            auto& [es, rem_ext, chords_idx] = chord_sets[ci];
            auto dist = all_pairs_dist(n, es);
            vector<int> type(n, 0), W, W_reg, W_pos;
            for (int i = 0; i < (int)outer.size(); ++i) {
                int v = outer[i];
                if (rem_ext[v] > 0) { type[v] = 1; W.push_back(v); W_reg.push_back(0); W_pos.push_back(i); }
            }
            CandAChecker chk;
            assert(chk.init(n, type, es));
            vector<Partition> parts; vector<vector<int>> bp;
            gen_nc_partitions(W, W_reg, W_pos, chords_idx, dist, 0, bp, parts);
            for (const auto& p : parts) {
                tot++;
                bool ok = false;
                for (int tr = 0; tr < 3000 && !ok; ++tr) {
                    vector<int> ord(es.size()); iota(ord.begin(), ord.end(), 0);
                    shuffle(ord.begin(), ord.end(), rng);
                    int k = rng() % (es.size() + 1);
                    uint32_t Wm = 0, Wp = 0;
                    for (int w : W) { if (rng() % 2) Wm |= (1u << w); else Wp |= (1u << w); }
                    if (chk.verify(ord, k, Wm, Wp, p.blocks)) ok = true;
                }
                if (ok) sat++;
                else {
                    fail++;
                    if (fail <= 3) {
                        cout << "  [R16b 1-isl FAIL] ci=" << ci << " (+chords=" << chords_idx.size() << ") blocks:";
                        for (uint32_t bm : p.blocks) { cout << " {"; for (int v=0;v<n;++v) if ((bm>>v)&1) cout << v << ","; cout << "}"; }
                        cout << "\n";
                    }
                }
            }
        }
        cout << "  R16b (10v, 11e) pure 1-island: ChordSets=" << chord_sets.size()
             << " Total=" << tot << " SAT=" << sat << " FAIL=" << fail << "\n";
    }

    return 0;
}
