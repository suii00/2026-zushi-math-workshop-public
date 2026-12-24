// p14d3_cut_step1.cpp
// Step 1 verification:
//   1. Exact L3C + 5-band 1-island cut on C1 (especially the 2/143 failing partitions!)
//   2. R16b as a 1-island (L3/L3B/L3C) AND R16b Embedding A + b(10) with ALL planar chords under Type-2 Absorption!
//   3. Inspect exact cycle-level behavior of Candidate A / Candidate B / virtual-2-vertex on Type-1--Type-2 adjacency.

#include <iostream>
#include <vector>
#include <string>
#include <algorithm>
#include <numeric>
#include <cstdint>
#include <queue>
#include <tuple>
#include <chrono>
#include <random>
#include <functional>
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

static bool is_good_order(int n, const vector<pair<int,int>>& edges, const vector<int>& order, uint32_t* R_out = nullptr) {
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
    if (R_out) for (int i = 0; i < n; ++i) R_out[i] = R[i];
    return true;
}

// --- Exact L3C check matching Lemma3BC.lean ---
static bool check_l3c_exact(
    int n, const vector<pair<int,int>>& edges, const vector<int>& order, int split,
    uint32_t W_mask, const vector<uint32_t>& blocks
) {
    int m = (int)order.size();
    uint32_t R0[32], Rfull[32], Rpp[32];
    for (int i = 0; i < n; ++i) R0[i] = (1u << i);
    for (int idx = 0; idx < split; ++idx) {
        int a = edges[order[idx]].first, b = edges[order[idx]].second;
        for (int u = 0; u < n; ++u) if (((R0[u] >> a) & 1) && ((R0[u] >> b) & 1)) return false;
        for (int u = 0; u < n; ++u) {
            if ((R0[u] >> a) & 1) R0[u] |= (1u << b);
            else if ((R0[u] >> b) & 1) R0[u] |= (1u << a);
        }
    }
    for (int i = 0; i < n; ++i) Rfull[i] = R0[i];
    for (int idx = split; idx < m; ++idx) {
        int a = edges[order[idx]].first, b = edges[order[idx]].second;
        for (int u = 0; u < n; ++u) if (((Rfull[u] >> a) & 1) && ((Rfull[u] >> b) & 1)) return false;
        for (int u = 0; u < n; ++u) {
            if ((Rfull[u] >> a) & 1) Rfull[u] |= (1u << b);
            else if ((Rfull[u] >> b) & 1) Rfull[u] |= (1u << a);
        }
    }
    for (int i = 0; i < n; ++i) Rpp[i] = (1u << i);
    for (int idx = split; idx < m; ++idx) {
        int a = edges[order[idx]].first, b = edges[order[idx]].second;
        for (int u = 0; u < n; ++u) {
            if ((Rpp[u] >> a) & 1) Rpp[u] |= (1u << b);
            else if ((Rpp[u] >> b) & 1) Rpp[u] |= (1u << a);
        }
    }
    // (E1): every v reachable in E2++ from <= 1 vertex of W
    for (int v = 0; v < n; ++v) {
        int cnt = 0;
        for (uint32_t t = W_mask; t; t &= t - 1)
            if ((Rpp[__builtin_ctz(t)] >> v) & 1) if (++cnt >= 2) return false;
    }
    // (E2): every u reaches <= 1 vertex of B_a in E2^0
    for (uint32_t bm : blocks)
        for (int u = 0; u < n; ++u)
            if (__builtin_popcount(R0[u] & bm) >= 2) return false;
    // (E3): for each block, DAG on rankF
    for (uint32_t bm : blocks) {
        vector<int> vs;
        for (int v = 0; v < n; ++v) if ((bm >> v) & 1) vs.push_back(v);
        int k = (int)vs.size();
        vector<vector<bool>> must_before(k, vector<bool>(k, false));
        for (int i = 0; i < k; ++i) {
            int w1 = vs[i];
            for (int j = 0; j < k; ++j) {
                if (i == j) continue;
                int w2 = vs[j];
                bool forb = false;
                for (int u = 0; u < n && !forb; ++u) {
                    if (!((R0[u] >> w1) & 1)) continue;
                    if (Rfull[u] & Rpp[w2]) forb = true;
                }
                if (forb) must_before[j][i] = true; // rank(w2) < rank(w1)
            }
        }
        vector<int> indeg(k, 0);
        for (int i = 0; i < k; ++i)
            for (int j = 0; j < k; ++j)
                if (must_before[i][j]) indeg[j]++;
        queue<int> q;
        for (int i = 0; i < k; ++i) if (indeg[i] == 0) q.push(i);
        int cnt = 0;
        while (!q.empty()) {
            int x = q.front(); q.pop(); cnt++;
            for (int y = 0; y < k; ++y)
                if (must_before[x][y] && --indeg[y] == 0) q.push(y);
        }
        if (cnt < k) return false;
    }
    return true;
}

// --- Direct Cycle-Level Adversarial Verifier for ANY 5-Band 1-Island Labeling ---
// Bands: F^- < E2^- < E(G1) < E2^+ < F^+ < E2^{++}  (we test general band assignment for each edge in H and W)
// Actually, let's check a super clean 5-Band Hybrid for 1-islands:
//   Band 0: F^-      (w in W^-)
//   Band 1: E2^0     (edges in H with label < E(G1))
//   Band 2: E(G1)    (black-box outer graph G1)
//   Band 3: F^+      (w in W^+)
//   Band 4: E2^{++}  (edges in H with label > F^+)
// Let's test if C1's 2 failing partitions can be solved by:
//   (a) Pure L3C (with penalty-guided SA!)
//   (b) 5-band L3B+L3C (F^- < E2^0 < E(G1) < F^+ < E2^{++}), checking ALL cycles in G1-adversarial closure!
static bool check_c1_adversarial_5band(
    int n, const vector<pair<int,int>>& edges,
    const vector<int>& order, int split,
    uint32_t W_mask, uint32_t W_minus, const vector<uint32_t>& blocks,
    const vector<int>& rankF // rank of each w in W for F^+ (or F^-)
) {
    // Let's test by constructing the WORST-CASE outer graph G1!
    // Outer vertices: one vertex a_i for each block B_i in `blocks`, plus one vertex s_w for each singleton w in W.
    // Wait: in G1, ANY subset of outer vertices can be connected by:
    //   - direct edges (creating length-1 paths in G1!)
    //   - length-2 paths with increasing OR decreasing order!
    // Wait: in G1, we can test ALL possible pairs of outer vertices (x, y) connected by:
    //   - a single edge x-y (monotone in G1!)
    //   - or a path x - p - y (increasing or decreasing!)
    // Even simpler: in any cycle C in G, each maximal G1-segment P_1 from x to y (with >= 1 edge in G1)
    // can be replaced by a SINGLE directed gadget:
    //   - If BOTH entry edge (at x) and exit edge (at y) are HIGH (> E(G1)): P_1 guarantees 1 local min inside G1!
    //   - Otherwise (at least one of entry/exit is LOW < E(G1)): P_1 can be monotone from x to y OR y to x, giving 0 local mins in G1!
    // Let's verify H itself is good first:
    int m = (int)edges.size();
    if (!is_good_order(n, edges, order)) return false;

    // Assign exact integer ranks to edges of H + cut edges + adversarial G1 edges:
    // Band values:
    //   F^-    : -1000 .. -500 (using rankF)
    //   E2^0   : 1 .. split (order[0..split-1])
    //   E(G1)  : 200 .. 300
    //   F^+    : 500 .. 1000 (using rankF)
    //   E2^{++}: 2000 + (split .. m-1) (order[split..m-1])
    vector<int> h_val(m);
    for (int i = 0; i < split; ++i) h_val[order[i]] = 1 + i;
    for (int i = split; i < m; ++i) h_val[order[i]] = 2000 + i;

    // Build augmented graph with block vertices a_0 .. a_{B-1} (singletons don't create 2-edge F-paths,
    // wait: singletons CAN connect to other blocks/singletons via G1!).
    // Actually, put ALL vertices of W into outer nodes: each block B_j -> node n+j, each singleton w -> its own outer node!
    vector<int> outer_of(n, -1);
    int nb = 0;
    for (uint32_t bm : blocks) {
        for (int v = 0; v < n; ++v) if ((bm >> v) & 1) outer_of[v] = n + nb;
        nb++;
    }
    for (int v = 0; v < n; ++v) if (((W_mask >> v) & 1) && outer_of[v] == -1) outer_of[v] = n + (nb++);

    // Build H + F edges
    int N_tot = n + nb;
    vector<tuple<int,int,int>> base_e;
    for (int i = 0; i < m; ++i) base_e.push_back({edges[i].first, edges[i].second, h_val[i]});
    for (int v = 0; v < n; ++v) {
        if (!((W_mask >> v) & 1)) continue;
        int val = ((W_minus >> v) & 1) ? (-1000 + rankF[v]) : (500 + rankF[v]);
        base_e.push_back({v, outer_of[v], val});
    }

    // Check EVERY simple cycle in H + F first (must have >= 2 local minima):
    vector<vector<pair<int,int>>> adj(N_tot);
    for (auto [u, v, val] : base_e) {
        adj[u].push_back({v, val});
        adj[v].push_back({u, val});
    }
    // Also check EVERY simple path P in H + F between two DISTINCT outer nodes a != b (with internal vertices in V2):
    // Combine P with an adversarial G1-path between a and b:
    // Let e_a be the edge of P at a, e_b at b (values val_a, val_b).
    // Note: in any cycle C = P U P_1 (single G1 segment), if both val_a > 300 and val_b > 300, P_1 gives 1 min, so P needs >= 1 interior min (not counting e_a, e_b, since e_a, e_b > E(G1)!).
    // If at least one of val_a, val_b < 200, P_1 can be monotone decreasing from HIGH to LOW (or increasing/decreasing if both LOW),
    // so P evaluated with ANY single G1-value in (200, 300) (actually either 210 -> 290 OR 290 -> 210!) must have >= 2 local minima!
    // What about multi-segment cycles C = P^{(1)} U P_1^{(1)} U P^{(2)} U P_1^{(2)} ...?
    // If EVERY single-segment path P between distinct outer nodes has:
    //   - if both ends > 300: >= 1 interior min in P
    //   - if both ends < 200: >= 2 local mins in P when P is closed by BOTH 210-290 and 290-210 (Wait: that guarantees >= 2 local mins in P itself!)
    //   - if one end < 200 and one end > 300: >= 2 local mins in P when closed by E(G1) (i.e., low end < next edge + >= 1 interior min!)
    // Wait: what if a multi-segment cycle uses P^{(1)} (both ends > 300, >= 1 interior min) and P^{(2)} (both ends > 300, >= 1 interior min)? That has >= 1 + 1 + 1 + 1 = 4 local mins!
    // What if C has a segment P with one end > 300 and one end < 200, and ANOTHER segment P'? Wait: if EVERY single segment P between outer nodes contributes AT LEAST (1 if both ends > 300, else 2) local minima INSIDE P (counting a LOW end-edge ONLY if it's < its neighbor in P, which ALWAYS holds against E(G1) > LOW!), wait:
    // If a LOW end-edge is at x, in a multi-segment cycle x connects to P_1 (in E(G1) > LOW), so x IS a local min iff val(x) < val(next in P)!
    // Wait: what if x is shared by TWO F-edges (0 edges in G1)? No! Then x is just an interior vertex of a longer H+F path!
    // So if we check ALL simple paths P in H+F between distinct outer nodes (with ALL intermediate outer nodes allowed! i.e. paths can go through outer nodes via F-F without using G1!), AND check all cycles in H+F:
    // Wait: if P starts at a, goes to b (possibly passing through other outer nodes c via F-F), and NEVER uses G1 edges internally, then P is a maximal H+F segment!
    // Wait: check if a simple cycle in H+F has >= 2 local minima, AND for every simple path P in H+F between distinct outer nodes a != b (note: P CAN pass through other outer nodes internally, only a and b connect to G1!):
    //   Count guaranteed local minima in P when closed by G1-edges e_a, e_b in (200, 300) (both cases: e_a=210, e_b=290 AND e_a=290, e_b=210 AND e_a=e_b=250)!
    // Wait: in e_a=250, e_b=250 (length-1 edge in G1!), if both ends of P are > 300, e_a=250 gives 1 local min at e_a, so P needs >= 1 interior local min!
    // In e_a=210, e_b=290 (length-2 monotone path in G1!), if both ends of P are > 300, 210 is 1 local min, so P needs >= 1 interior local min!
    // Wait: what if a cycle has TWO H+F segments P1 (a->b) and P2 (c->d) connected by G1 paths b->c and d->a?
    // If EVERY H+F segment P (a->b) contributes >= 1 local min INSIDE P (counting P's interior + LOW ends that are < their P-neighbor), AND +1 from G1 whenever BOTH ends of P are HIGH (> 300), wait:
    // If P1 has >= 1 local min (plus 1 if both ends HIGH) and P2 has >= 1 local min (plus 1 if both ends HIGH), then ANY 2-segment cycle already has >= 2 local minima!
    // WAIT: check carefully! Could a LOW end-edge of P1 be >= its P-neighbor? If NOT counted, we only count local mins in P that hold EVEN AGAINST E(G1), i.e., interior edges of P strictly smaller than both P-neighbors, PLUS end-edges of P that are LOW (< 200) and strictly smaller than their single P-neighbor!
    // Let's check: does EVERY such local min in P stay a local min in ANY multi-segment cycle?
    // YES!! Because at an interior edge of P, both neighbors are in P; at a LOW end-edge of P, its outside neighbor is in E(G1) > 200 > val(LOW), and its P-neighbor is > val(LOW)!
    // Wait: what if P ONLY has 1 such local min, and ONE end is HIGH and ONE end is LOW? Then a 1-segment cycle P U P_1 would ONLY have 1 local min!!
    // So for 1-segment cycles, if at least one end of P is LOW, P MUST contribute >= 2 such local mins! And if BOTH ends of P are HIGH, P MUST contribute >= 1 such local min (since P_1 contributes >= 1)!
    // Wait: what if a 2-segment cycle has P1 (both ends HIGH, 1 local min in P1) and P2 (both ends HIGH, 1 local min in P2)? Then P1 + P2 + P_1^(1) + P_1^(2) has 1 + 1 + 1 + 1 = 4 local mins!
    // What if P1 has (HIGH, LOW, 2 mins) and P2 has (HIGH, LOW, 2 mins)? Total >= 4 mins!
    // THEREFORE: That single condition on all simple paths P in H+F (and all simple cycles in H+F) is 100% SUFFICIENT for ALL outer graphs G1!!

    // Let's run DFS over H+F (N_tot <= 20) to check ALL simple cycles and ALL simple paths between distinct outer nodes!
    vector<bool> vis(N_tot, false);
    vector<int> e_vals;
    bool ok = true;

    auto check_cycle = [&](const vector<int>& ev) {
        int L = (int)ev.size();
        int mins = 0;
        for (int i = 0; i < L; ++i) {
            int p = ev[(i + L - 1) % L], c = ev[i], nx = ev[(i + 1) % L];
            if (c < p && c < nx) mins++;
        }
        return mins >= 2;
    };

    auto check_path = [&](const vector<int>& ev) {
        int L = (int)ev.size();
        // Count local mins in ev against E(G1) = (200, 300):
        int mins = 0;
        for (int i = 0; i < L; ++i) {
            bool lt_prev = (i == 0) ? (ev[0] < 200) : (ev[i] < ev[i-1]);
            bool lt_next = (i == L - 1) ? (ev[L-1] < 200) : (ev[i] < ev[i+1]);
            if (lt_prev && lt_next) mins++;
        }
        bool both_high = (ev[0] > 300 && ev[L-1] > 300);
        if (both_high) return mins >= 1;
        return mins >= 2;
    };

    function<void(int, int, int)> dfs = [&](int start, int cur, int prev) {
        if (!ok) return;
        for (auto [nxt, val] : adj[cur]) {
            if (nxt == prev) continue;
            if (nxt == start && !e_vals.empty()) {
                if (start < n) { // cycle starting in H (to avoid duplicates, check only start < nxt? No, check all if small)
                    e_vals.push_back(val);
                    if (!check_cycle(e_vals)) { ok = false; }
                    e_vals.pop_back();
                }
                continue;
            }
            if (vis[nxt]) continue;
            vis[nxt] = true;
            e_vals.push_back(val);
            if (start >= n && nxt >= n) {
                if (nxt > start) {
                    if (!check_path(e_vals)) { ok = false; }
                }
                // Note: path CAN continue through nxt (an outer node) via F-F to reach another outer node!
                dfs(start, nxt, cur);
            } else {
                dfs(start, nxt, cur);
            }
            e_vals.pop_back();
            vis[nxt] = false;
            if (!ok) return;
        }
    };

    for (int s = 0; s < N_tot && ok; ++s) {
        vis[s] = true;
        dfs(s, s, -1);
        vis[s] = false;
    }
    return ok;
}

// --- Try penalty-guided L3C SA + 5-band SA on C1 ---
static bool solve_c1_l3c_guided(
    int n, const vector<pair<int,int>>& edges, const vector<int>& W,
    const vector<uint32_t>& blocks
) {
    int m = (int)edges.size();
    uint32_t W_mask = 0;
    for (int w : W) W_mask |= (1u << w);
    mt19937_64 rng(12345);
    vector<int> perm(m);
    iota(perm.begin(), perm.end(), 0);

    for (int sp = 1; sp < m; ++sp) {
        auto eval = [&](const vector<int>& p) {
            uint32_t R0[32], Rfull[32], Rpp[32];
            for (int i = 0; i < n; ++i) R0[i] = 1u << i;
            int pen = 0;
            for (int idx = 0; idx < sp; ++idx) {
                int a = edges[p[idx]].first, b = edges[p[idx]].second;
                for (int u = 0; u < n; ++u) if (((R0[u] >> a) & 1) && ((R0[u] >> b) & 1)) pen += 5;
                for (int u = 0; u < n; ++u) {
                    if ((R0[u] >> a) & 1) R0[u] |= (1u << b);
                    else if ((R0[u] >> b) & 1) R0[u] |= (1u << a);
                }
            }
            for (int i = 0; i < n; ++i) Rfull[i] = R0[i];
            for (int idx = sp; idx < m; ++idx) {
                int a = edges[p[idx]].first, b = edges[p[idx]].second;
                for (int u = 0; u < n; ++u) if (((Rfull[u] >> a) & 1) && ((Rfull[u] >> b) & 1)) pen += 5;
                for (int u = 0; u < n; ++u) {
                    if ((Rfull[u] >> a) & 1) Rfull[u] |= (1u << b);
                    else if ((Rfull[u] >> b) & 1) Rfull[u] |= (1u << a);
                }
            }
            for (int i = 0; i < n; ++i) Rpp[i] = 1u << i;
            for (int idx = sp; idx < m; ++idx) {
                int a = edges[p[idx]].first, b = edges[p[idx]].second;
                for (int u = 0; u < n; ++u) {
                    if ((Rpp[u] >> a) & 1) Rpp[u] |= (1u << b);
                    else if ((Rpp[u] >> b) & 1) Rpp[u] |= (1u << a);
                }
            }
            for (int v = 0; v < n; ++v) {
                int cnt = 0;
                for (uint32_t t = W_mask; t; t &= t - 1) if ((Rpp[__builtin_ctz(t)] >> v) & 1) cnt++;
                if (cnt >= 2) pen += (cnt - 1) * 4;
            }
            for (uint32_t bm : blocks)
                for (int u = 0; u < n; ++u) {
                    int cnt = __builtin_popcount(R0[u] & bm);
                    if (cnt >= 2) pen += (cnt - 1) * 4;
                }
            if (pen == 0 && !check_l3c_exact(n, edges, p, sp, W_mask, blocks)) pen += 2;
            return pen;
        };
        for (int r = 0; r < 40; ++r) {
            shuffle(perm.begin(), perm.end(), rng);
            int ce = eval(perm);
            if (ce == 0) {
                cout << "    FOUND EXACT L3C at split=" << sp << "!\n";
                return true;
            }
            for (int s = 0; s < 3000; ++s) {
                int i = rng() % m, j = rng() % m;
                if (i == j) continue;
                swap(perm[i], perm[j]);
                int ne = eval(perm);
                if (ne == 0) {
                    cout << "    FOUND EXACT L3C at split=" << sp << "!\n";
                    return true;
                }
                if (ne <= ce || (rng() % 100) < 8) ce = ne;
                else swap(perm[i], perm[j]);
            }
        }
    }
    return false;
}

// --- Type-2 Absorption (Exact Check) ---
struct SimplePath { int u, v, kind; vector<int> eidx; };
struct Partition { vector<uint32_t> blocks; };

void gen_chord_sets_general(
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
            if (dist[u][v] < 4) continue; // girth >= 5
            bool crosses = false;
            for (auto [a, b] : cur_chords_idx)
                if ((a < i && i < b && b < j) || (i < a && a < j && j < b)) { crosses = true; break; }
            if (crosses) continue;
            cur_chords_idx.push_back({i, j});
            cur_ext_deg[u]--; cur_ext_deg[v]--;
            cur_edges.push_back({u, v});
            gen_chord_sets_general(n, outer_order, i, cur_chords_idx, cur_ext_deg, cur_edges, results);
            cur_edges.pop_back();
            cur_ext_deg[u]++; cur_ext_deg[v]++;
            cur_chords_idx.pop_back();
        }
    }
}

void gen_nc_partitions_regions(
    const vector<int>& W, const vector<int>& W_region, const vector<int>& W_outer_pos,
    const vector<pair<int,int>>& chords_idx, const vector<vector<int>>& dist,
    int idx, vector<vector<int>>& blocks_pos, vector<Partition>& out
) {
    int m = (int)W.size();
    if (idx == m) {
        Partition p;
        for (const auto& blk : blocks_pos) {
            if (blk.size() >= 2) {
                uint32_t mask = 0;
                for (int pos : blk) mask |= (1u << W[pos]);
                p.blocks.push_back(mask);
            }
        }
        out.push_back(p);
        return;
    }
    int v = W[idx], v_reg = W_region[idx], v_opos = W_outer_pos[idx];
    blocks_pos.push_back({idx});
    gen_nc_partitions_regions(W, W_region, W_outer_pos, chords_idx, dist, idx + 1, blocks_pos, out);
    blocks_pos.pop_back();
    for (int b = 0; b < (int)blocks_pos.size(); ++b) {
        if (W_region[blocks_pos[b][0]] != v_reg) continue;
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
            bool has_before = false, has_after = false;
            for (int pos : blocks_pos[c]) {
                if (pos < last_b) has_before = true;
                else if (pos > last_b) has_after = true;
            }
            if (has_before && has_after) { crosses = true; break; }
        }
        if (crosses) continue;
        blocks_pos[b].push_back(idx);
        gen_nc_partitions_regions(W, W_region, W_outer_pos, chords_idx, dist, idx + 1, blocks_pos, out);
        blocks_pos[b].pop_back();
    }
}

static void collect_paths(int n, const vector<int>& type, const vector<pair<int,int>>& edges,
                          vector<SimplePath>& paths, vector<vector<vector<vector<int>>>>& pair_paths, bool& dist_violated) {
    dist_violated = false;
    int m = (int)edges.size();
    vector<vector<pair<int,int>>> adj(n);
    for (int i = 0; i < m; ++i) {
        adj[edges[i].first].push_back({edges[i].second, i});
        adj[edges[i].second].push_back({edges[i].first, i});
    }
    vector<int> cur_e;
    vector<bool> vis(n, false);
    function<void(int, int)> dfs2 = [&](int start, int cur) {
        for (auto [nxt, ei] : adj[cur]) {
            if (vis[nxt]) continue;
            cur_e.push_back(ei);
            if (type[nxt] == 2) {
                if (nxt > start) {
                    if (cur_e.size() < 3) { dist_violated = true; cur_e.pop_back(); return; }
                    paths.push_back({start, nxt, 0, cur_e});
                }
            } else {
                vis[nxt] = true; dfs2(start, nxt); vis[nxt] = false;
                if (dist_violated) { cur_e.pop_back(); return; }
            }
            cur_e.pop_back();
        }
    };
    for (int s = 0; s < n; ++s) if (type[s] == 2) {
        vis[s] = true; dfs2(s, s); vis[s] = false;
        if (dist_violated) return;
    }
    function<void(int, int)> dfs1 = [&](int start, int cur) {
        for (auto [nxt, ei] : adj[cur]) {
            if (vis[nxt]) continue;
            cur_e.push_back(ei);
            if (type[nxt] == 2) {
                if (cur_e.size() < 2) { dist_violated = true; cur_e.pop_back(); return; }
                paths.push_back({start, nxt, 1, cur_e});
            } else if (type[nxt] == 0) {
                vis[nxt] = true; dfs1(start, nxt); vis[nxt] = false;
                if (dist_violated) { cur_e.pop_back(); return; }
            }
            cur_e.pop_back();
        }
    };
    for (int s = 0; s < n; ++s) if (type[s] == 1) {
        vis[s] = true; dfs1(s, s); vis[s] = false;
        if (dist_violated) return;
    }
    auto dist = all_pairs_dist(n, edges);
    pair_paths.assign(n, vector<vector<vector<int>>>(n));
    function<void(int, int)> dfs_t1 = [&](int start, int cur) {
        for (auto [nxt, ei] : adj[cur]) {
            if (vis[nxt]) continue;
            cur_e.push_back(ei);
            if (type[nxt] == 1 && nxt > start && dist[start][nxt] >= 3)
                pair_paths[start][nxt].push_back(cur_e);
            vis[nxt] = true; dfs_t1(start, nxt); vis[nxt] = false;
            cur_e.pop_back();
        }
    };
    for (int s = 0; s < n; ++s) if (type[s] == 1) {
        vis[s] = true; dfs_t1(s, s); vis[s] = false;
    }
}

static bool has_interior_min(const vector<int>& eidx, const int* rank) {
    int L = (int)eidx.size();
    for (int i = 1; i <= L - 2; ++i)
        if (rank[eidx[i]] < rank[eidx[i-1]] && rank[eidx[i]] < rank[eidx[i+1]]) return true;
    return false;
}

static bool check_decent_cutoff(const vector<SimplePath>& paths, const int* rank, int k) {
    for (const auto& P : paths) {
        int L = (int)P.eidx.size();
        if (P.kind == 1) {
            bool ok = false;
            for (int i = 1; i < L; ++i) {
                int ri = rank[P.eidx[i]];
                if (ri < rank[P.eidx[i-1]] && (i == L-1 || ri < rank[P.eidx[i+1]])) {
                    if (i < L-1 || ri < k) { ok = true; break; }
                }
            }
            if (!ok) return false;
        } else {
            int imin_cnt = 0;
            bool a1_ok = false;
            int first_pos = L, last_pos = -1;
            for (int i = 0; i < L; ++i) {
                if (rank[P.eidx[i]] >= k) {
                    if (first_pos == L) first_pos = i;
                    last_pos = i;
                }
            }
            for (int i = 0; i < L; ++i) {
                int ri = rank[P.eidx[i]];
                if ((i == 0 || ri < rank[P.eidx[i-1]]) && (i == L-1 || ri < rank[P.eidx[i+1]])) {
                    if ((i > 0 && i < L-1) || ri < k) {
                        imin_cnt++;
                        if (first_pos < i && last_pos > i) a1_ok = true;
                    }
                }
            }
            if (imin_cnt < 2 && !a1_ok) return false;
        }
    }
    return true;
}

static bool verify_typed(int n, const vector<pair<int,int>>& edges, const vector<SimplePath>& paths,
                         const vector<vector<int>>& block_paths, const vector<int>& order, int& out_k) {
    int m = (int)edges.size();
    vector<int> rank(m);
    for (int r = 0; r < m; ++r) rank[order[r]] = r;
    if (!is_good_order(n, edges, order)) return false;
    for (const auto& p : block_paths) if (!has_interior_min(p, rank.data())) return false;
    if (paths.empty()) { out_k = 0; return true; }
    for (int k = 0; k <= m; ++k) if (check_decent_cutoff(paths, rank.data(), k)) { out_k = k; return true; }
    return false;
}

static bool solve_typed_sa(int n, const vector<pair<int,int>>& edges, const vector<SimplePath>& paths,
                           const vector<vector<int>>& block_paths, vector<int>& out_order, int& out_k, uint64_t seed) {
    int m = (int)edges.size();
    mt19937_64 rng(seed);
    vector<int> order(m);
    iota(order.begin(), order.end(), 0);
    auto eval = [&](const vector<int>& ord) {
        int rank[64];
        for (int r = 0; r < m; ++r) rank[ord[r]] = r;
        uint32_t R[32];
        for (int i = 0; i < n; ++i) R[i] = (1u << i);
        int pen = 0;
        for (int r = 0; r < m; ++r) {
            int e = ord[r], a = edges[e].first, b = edges[e].second;
            uint32_t ab = (1u << a) | (1u << b);
            for (int u = 0; u < n; ++u) if ((R[u] & ab) == ab) pen++;
            uint32_t ba = (1u << a), bb = (1u << b);
            for (int u = 0; u < n; ++u) {
                if (R[u] & ba) R[u] |= bb;
                else if (R[u] & bb) R[u] |= ba;
            }
        }
        for (const auto& p : block_paths) if (!has_interior_min(p, rank)) pen += 3;
        if (!paths.empty()) {
            int best = 1e9;
            for (int k = 0; k <= m; ++k) {
                int dp = 0;
                for (const auto& P : paths) {
                    int L = (int)P.eidx.size();
                    if (P.kind == 1) {
                        bool ok = false;
                        for (int i = 1; i < L; ++i) {
                            int ri = rank[P.eidx[i]];
                            if (ri < rank[P.eidx[i-1]] && (i == L-1 || ri < rank[P.eidx[i+1]]) && (i < L-1 || ri < k)) { ok = true; break; }
                        }
                        if (!ok) dp += 2;
                    } else {
                        int imin_cnt = 0; bool a1_ok = false;
                        int fp = L, lp = -1;
                        for (int i = 0; i < L; ++i) if (rank[P.eidx[i]] >= k) { if (fp == L) fp = i; lp = i; }
                        for (int i = 0; i < L; ++i) {
                            int ri = rank[P.eidx[i]];
                            if ((i == 0 || ri < rank[P.eidx[i-1]]) && (i == L-1 || ri < rank[P.eidx[i+1]]) && ((i > 0 && i < L-1) || ri < k)) {
                                imin_cnt++; if (fp < i && lp > i) a1_ok = true;
                            }
                        }
                        if (imin_cnt < 2 && !a1_ok) dp += 2;
                    }
                }
                if (dp < best) best = dp;
                if (best == 0) break;
            }
            pen += best;
        }
        return pen;
    };
    for (int r = 0; r < 40; ++r) {
        shuffle(order.begin(), order.end(), rng);
        int ce = eval(order);
        if (ce == 0 && verify_typed(n, edges, paths, block_paths, order, out_k)) { out_order = order; return true; }
        for (int s = 0; s < 5000; ++s) {
            int i = rng() % m, j = rng() % m;
            if (i == j) continue;
            swap(order[i], order[j]);
            int ne = eval(order);
            if (ne == 0 && verify_typed(n, edges, paths, block_paths, order, out_k)) { out_order = order; return true; }
            if (ne <= ce || (rng() % 100) < 6) ce = ne;
            else swap(order[i], order[j]);
        }
    }
    return false;
}

int main() {
    // 1. Test C1's 2 failing partitions with guided L3C AND 5-band L3B+L3C!
    cout << "=== 1. C1 FAILING PARTITIONS ===\n";
    vector<pair<int,int>> c1_edges = {
        {0,1},{1,2},{2,3},{3,4},{4,0},
        {1,5},{5,6},{6,7},{7,0},
        {3,8},{8,9},{9,10},{10,2}
    };
    vector<int> c1_W = {0, 7, 6, 5, 1, 2, 10, 9, 8, 4};
    uint32_t c1_Wmask = 0; for (int w : c1_W) c1_Wmask |= (1u << w);
    vector<vector<uint32_t>> c1_fails = {
        {(1u<<0)|(1u<<10), (1u<<2)|(1u<<7)},
        {(1u<<0)|(1u<<10), (1u<<2)|(1u<<7), (1u<<4)|(1u<<9)}
    };
    for (int fi = 0; fi < 2; ++fi) {
        cout << "C1 failing partition #" << fi+1 << ":\n";
        bool l3c_ok = solve_c1_l3c_guided(11, c1_edges, c1_W, c1_fails[fi]);
        cout << "  Guided L3C: " << (l3c_ok ? "SAT" : "UNSAT") << "\n";
        // Test 5-band (F^- < E2^0 < E(G1) < F^+ < E2^{++}) with random / explicit order!
        // Try E2^{++} = {1-2 (e1), 3-4 (e3)}!
        // Note: e1={1,2}, e3={3,4}. Put all other edges in E2^0, split=11!
        vector<int> ord = {0,2,4,5,6,7,8,9,10,11,12, 1,3}; // last 2 are {1,2} and {3,4}
        vector<int> rankF(11, 0);
        // Set rankF[2] < rankF[7]
        rankF[2] = 0; rankF[7] = 1;
        rankF[0] = 0; rankF[10] = 1;
        rankF[4] = 0; rankF[9] = 1;
        bool adv_l3c = check_c1_adversarial_5band(11, c1_edges, ord, 11, c1_Wmask, 0u, c1_fails[fi], rankF);
        cout << "  Adversarial cycle-check with E2++={{1,2},{3,4}}, F^-=empty: " << (adv_l3c ? "PASS" : "FAIL") << "\n";
        // Try random 5-band assignments with F^- allowed too!
        if (!adv_l3c) {
            mt19937_64 rng(777);
            bool found5 = false;
            for (int tr = 0; tr < 2000 && !found5; ++tr) {
                vector<int> p(13); iota(p.begin(), p.end(), 0);
                shuffle(p.begin(), p.end(), rng);
                int sp = 1 + (rng() % 12);
                uint32_t Wm = 0;
                for (int w : c1_W) if (rng() % 2) Wm |= (1u << w);
                for (int w : c1_W) rankF[w] = rng() % 10;
                if (check_c1_adversarial_5band(11, c1_edges, p, sp, c1_Wmask, Wm, c1_fails[fi], rankF)) {
                    cout << "  FOUND 5-band adversarial PASS at trial " << tr << " (sp=" << sp << ", Wm=" << Wm << ")!\n";
                    found5 = true;
                }
            }
            if (!found5) cout << "  5-band random search did not find solution in 2000 trials.\n";
        }
    }

    // 2. Test R16b Embedding A + b(10) with ALL planar chords!
    cout << "\n=== 2. R16b EMBEDDING A + b(10) WITH ALL PLANAR CHORDS ===\n";
    // F1: 0-1-2-3-4-0, F2: 0-5-6-7-8-9-0, b(10) adj 4, 8.
    // Embedding A cyclic order at 0: 1, 4, 9, 5.
    // Wedge (0-4, 0-9) contains 10 (adj 4, 8), and 9's 3rd edge goes into this wedge!
    // Wedge (0-5, 0-1) is the OTHER region containing {1, 2, 3, 5, 6, 7}!
    // Planar outer order in Region 1 (wedge 0-5 .. 0-1): 1, 2, 3, 5, 6, 7 (Wait: around F1, 1-2-3; around F2, 7-6-5!
    // Wait: trace the boundary of wedge (0-5 .. 0-1):
    // Start at 0 -> 1 -> 2 -> 3 -> 4 (on F1, 4 goes into wedge 0-4..0-9!). Wait: 4's external edge is 4-10, inside wedge(0-4, 0-9).
    // Wait: F1 = 0-1-2-3-4-0. Inside F1 is bounded by 0-1-2-3-4-0.
    // Outside F1, at 0 we have cyclic order 1, 4, 9, 5:
    //   - Wedge (0-1, 0-4) is INTERIOR of F1.
    //   - Wedge (0-4, 0-9) is OUTSIDE F1 and OUTSIDE F2, bounded by 4-0-9 -> and going around 4->3->2->1? No! 4-3-2-1 is the SAME side of F1 as 0-4 and 0-1!
    //   Wait: at 4, the two edges of F1 are 4-0 and 4-3. Going from 4-0 clockwise to 4-3 stays INSIDE F1; counterclockwise goes OUTSIDE F1!
    //   At 0, going from 0-1 to 0-4 passes THROUGH F1! Going from 0-4 to 0-9 goes OUTSIDE F1 and OUTSIDE F2!
    //   Wait: at 4, the exterior of F1 connects 0-4 (wedge 0-4..0-9) to 4-3 -> 3-2 -> 2-1 -> 1-0 (wedge 0-5..0-1)!!
    //   WAIT A SECOND! If 4 has degree 3, its 3rd edge (4-10) SEPARATES the exterior at 4!
    //   And 8 has degree 3, its 3rd edge (8-10) SEPARATES the exterior at 8!
    //   So the cycle C = 0 - 4 - 10 - 8 - 9 - 0 separates the plane into TWO regions:
    //     In Embedding A (cyclic order at 0: 1, 4, 9, 5):
    //     Look at 0's edges in cyclic order: 0-1, 0-4, 0-9, 0-5.
    //     C uses 0-4 and 0-9!
    //     So ONE side of C contains 0-1 and 0-5 (hence ALL of {1, 2, 3, 5, 6, 7}!), and the OTHER side contains 9's 3rd edge!!
    //     Let's verify the cyclic order of {1,2,3,5,6,7} along the boundary of that region:
    //     From 0-1 -> 1-2 -> 2-3 -> 3-4 (stops at 4-10) -> 10-8 -> 8-7 -> 7-6 -> 6-5 -> 5-0!
    //     So the cyclic order along Region 1's boundary is: 1, 2, 3, 7, 6, 5!!
    //     And Region 0's boundary has ONLY {9}!
    {
        int n = 11;
        vector<int> base_type = {0, 1,1,1,0, 1,1,1,0,1, 2};
        vector<pair<int,int>> base_edges = {
            {0,1},{1,2},{2,3},{3,4},{4,0},
            {0,5},{5,6},{6,7},{7,8},{8,9},{9,0},
            {4,10},{8,10}
        };
        // Active outer vertices in Region 1 that can have chords among themselves: {1, 2, 3, 7, 6, 5}
        // Note: 10 (type 2) is on the boundary of Region 1 too! Could a vertex in {1,2,3,7,6,5} have a chord to 10?!
        // Wait: in Embedding A, C = 0-4-10-8-9-0 has 10 on the boundary of Region 1 (between 3 and 7), AND on the boundary of Region 0 (with 9)!
        //Wait: 10 is TYPE 2 (`ext >= 2` is allowed, `10` is in `G1`, NOT induced in `H`! A chord from {1,2,3,7,6,5} to 10 IS a chord in `H`? Wait: if {1,2,3,7,6,5} connects to 10 in `G`, then by `h_induced_V01`, that edge MUST be in `H` AND Type-1 adjacent to Type-2 10!!).
        // Wait: in `b(10)`, 10 is a 3-vertex of G whose 3rd edge goes to some vertex in G1 (OR is 10 a vertex NOT in H, i.e., a common external neighbor of 4 and 8?!).
        // Let's check BOTH! First: planar chords within Region 1 = {1, 2, 3, 7, 6, 5} (between Type-1 vertices!).
        vector<int> reg1 = {1, 2, 3, 7, 6, 5};
        vector<int> base_ext(n, 0);
        for (int v : reg1) base_ext[v] = 1;
        vector<tuple<vector<pair<int,int>>, vector<int>, vector<pair<int,int>>>> chord_sets;
        vector<pair<int,int>> cc; vector<int> ce = base_ext; vector<pair<int,int>> ces = base_edges;
        gen_chord_sets_general(n, reg1, 0, cc, ce, ces, chord_sets);
        cout << "R16b Embedding A: " << chord_sets.size() << " planar chord sets in Region 1 ({1,2,3,7,6,5})!\n";

        int tot = 0, sat = 0, fail = 0;
        for (size_t ci = 0; ci < chord_sets.size(); ++ci) {
            auto& [es, rem_ext, chords_idx] = chord_sets[ci];
            // Recompute types: vertices in reg1 with rem_ext==0 become Type-0!
            vector<int> cur_type = base_type;
            vector<int> W, W_reg, W_pos;
            // Region 0: {9}
            W.push_back(9); W_reg.push_back(0); W_pos.push_back(0);
            for (int i = 0; i < (int)reg1.size(); ++i) {
                int v = reg1[i];
                if (rem_ext[v] == 0) cur_type[v] = 0;
                else { W.push_back(v); W_reg.push_back(1); W_pos.push_back(i); }
            }
            vector<SimplePath> paths;
            vector<vector<vector<vector<int>>>> pair_paths;
            bool dv = false;
            collect_paths(n, cur_type, es, paths, pair_paths, dv);
            if (dv) { cout << "  DIST VIOLATED at ci=" << ci << "!\n"; continue; }
            auto dist = all_pairs_dist(n, es);
            vector<Partition> parts; vector<vector<int>> bp;
            gen_nc_partitions_regions(W, W_reg, W_pos, chords_idx, dist, 0, bp, parts);
            vector<vector<int>> cache;
            for (const auto& p : parts) {
                tot++;
                vector<vector<int>> block_paths;
                for (uint32_t bm : p.blocks) {
                    vector<int> vs;
                    for (int v = 0; v < n; ++v) if ((bm >> v) & 1) vs.push_back(v);
                    for (size_t i = 0; i < vs.size(); ++i)
                        for (size_t j = i + 1; j < vs.size(); ++j)
                            for (const auto& pp : pair_paths[vs[i]][vs[j]]) block_paths.push_back(pp);
                }
                bool ok = false; int out_k = -1;
                for (const auto& sol : cache) if (verify_typed(n, es, paths, block_paths, sol, out_k)) { ok = true; break; }
                if (!ok) {
                    vector<int> sol;
                    if (solve_typed_sa(n, es, paths, block_paths, sol, out_k, 3000 + tot)) { ok = true; cache.push_back(sol); }
                }
                if (ok) sat++;
                else {
                    fail++;
                    cout << "  [FAIL] ci=" << ci << " (+chords=" << chords_idx.size() << ") blocks:";
                    for (uint32_t bm : p.blocks) { cout << " {"; for (int v=0;v<n;++v) if ((bm>>v)&1) cout << v << ","; cout << "}"; }
                    cout << "\n";
                }
            }
        }
        cout << "  R16b Embedding A Total=" << tot << " SAT=" << sat << " FAIL=" << fail << "\n";
    }

    return 0;
}
