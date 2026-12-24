// test_lemma3b.cpp
// Verifies Edge-Split Lemma 3B (both adversarial brute-force proof check AND
// exact testing on the 4 previously-UNSAT 1-islands from Waves 1-5).
//
// Edge-Split Lemma 3B:
//   Let V(G) = V1 \sqcup V2 with G2 = G[V2] a 1-island, W = {w in V2 : deg_{V1}(w) = 1},
//   blocks B_a = N_G(a) \cap V2 for a in A subseteq V1.
//   Partition W = W^- \sqcup W^+ (at the edge/vertex-in-W level, NOT necessarily keeping B_a together!).
//   Place F^- = E(V1, W^-) in (-2,-1), E(G1),E(G2) in (0,1), F^+ = E(V1, W^+) in (2,3).
//   Sufficient (and necessary over all good (G1, phi1)) conditions on good (G2, phi2):
//     (C1) No w^- in W^- reaches any w^+ in W^+ in (G2, phi2).
//     (C2') For each block B_a and each v in V2, at most one w^- in B_a \cap W^- reaches v.
//     (C3') For each block B_a and each u in V2, u reaches at most one w^+ in B_a \cap W^+.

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

// Check if an edge order is a good (unique-monotone-path) labeling of (n, edges).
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

// Check Edge-Split Lemma 3B conditions for a fixed (order, W_minus_mask, W_plus_mask).
static bool check_l3b_conditions(
    int n, const vector<pair<int,int>>& edges, const vector<int>& order,
    const vector<uint32_t>& blocks, uint32_t W_minus, uint32_t W_plus
) {
    uint32_t R[32];
    if (!is_good_order(n, edges, order, R)) return false;
    // (C1): No w^- in W^- reaches any w^+ in W^+
    for (int w = 0; w < n; ++w) {
        if ((W_minus >> w) & 1) {
            if (R[w] & W_plus) return false;
        }
    }
    // (C2'): For each block B_a and each v in V2, at most one w^- in B_a \cap W^- reaches v
    // (C3'): For each block B_a and each u in V2, u reaches at most one w^+ in B_a \cap W^+
    for (uint32_t bm : blocks) {
        uint32_t bm_minus = bm & W_minus;
        uint32_t bm_plus  = bm & W_plus;
        if (__builtin_popcount(bm_minus) >= 2) {
            for (int v = 0; v < n; ++v) {
                int cnt = 0;
                for (uint32_t t = bm_minus; t; t &= t - 1) {
                    int w = __builtin_ctz(t);
                    if ((R[w] >> v) & 1) {
                        if (++cnt >= 2) return false;
                    }
                }
            }
        }
        if (__builtin_popcount(bm_plus) >= 2) {
            for (int u = 0; u < n; ++u) {
                if (__builtin_popcount(R[u] & bm_plus) >= 2) return false;
            }
        }
    }
    return true;
}

// Adversarial brute-force proof check:
// Given a Lemma 3B certificate (order, W_minus, W_plus) for (G2, blocks, W),
// attach a graph G1 on the external vertices A (one per block + one per singleton in W),
// add random good labelings of G1 (including dense G1 with chords/paths between all A),
// and verify that the combined labeling on G = G1 U G2 U F is ALWAYS good!
static void adversarial_verify(
    int n2, const vector<pair<int,int>>& edges2, const vector<int>& order2,
    const vector<int>& W, const vector<uint32_t>& blocks,
    uint32_t W_minus, uint32_t W_plus, int trials = 200
) {
    // Map each w in W to an external vertex id in [n2, n2 + |A|)
    vector<int> ext_id(n2, -1);
    int next_ext = n2;
    for (uint32_t bm : blocks) {
        for (int v = 0; v < n2; ++v) if ((bm >> v) & 1) ext_id[v] = next_ext;
        next_ext++;
    }
    for (int w : W) {
        if (ext_id[w] == -1) ext_id[w] = next_ext++;
    }
    int n_tot = next_ext;
    int n1 = n_tot - n2;
    assert(n_tot <= 32);

    // Build all candidate edges in G1 (complete graph on A)
    vector<pair<int,int>> cand_g1;
    for (int i = n2; i < n_tot; ++i)
        for (int j = i + 1; j < n_tot; ++j)
            cand_g1.push_back({i, j});

    mt19937_64 rng(12345);
    for (int t = 0; t < trials; ++t) {
        // Greedily build a maximal good G1 labeling on A
        shuffle(cand_g1.begin(), cand_g1.end(), rng);
        vector<pair<int,int>> g1_edges;
        uint32_t R1[32];
        for (int i = n2; i < n_tot; ++i) R1[i] = (1u << i);
        for (auto [u, v] : cand_g1) {
            bool ok = true;
            for (int x = n2; x < n_tot; ++x)
                if (((R1[x] >> u) & 1) && ((R1[x] >> v) & 1)) { ok = false; break; }
            if (ok) {
                g1_edges.push_back({u, v});
                for (int x = n2; x < n_tot; ++x) {
                    if ((R1[x] >> u) & 1) R1[x] |= (1u << v);
                    else if ((R1[x] >> v) & 1) R1[x] |= (1u << u);
                }
            }
        }
        // Build combined edge list in order: F^- (random order), G1, G2, F^+ (random order)
        vector<pair<int,int>> f_minus, f_plus;
        for (int w : W) {
            if ((W_minus >> w) & 1) f_minus.push_back({ext_id[w], w});
            else f_plus.push_back({ext_id[w], w});
        }
        shuffle(f_minus.begin(), f_minus.end(), rng);
        shuffle(f_plus.begin(), f_plus.end(), rng);

        vector<pair<int,int>> all_edges;
        for (auto e : f_minus) all_edges.push_back(e);
        // Interleave G1 and G2 randomly in (0, 1)
        size_t i1 = 0, i2 = 0;
        while (i1 < g1_edges.size() || i2 < order2.size()) {
            if (i1 < g1_edges.size() && (i2 == order2.size() || (rng() & 1))) {
                all_edges.push_back(g1_edges[i1++]);
            } else {
                all_edges.push_back(edges2[order2[i2++]]);
            }
        }
        for (auto e : f_plus) all_edges.push_back(e);

        vector<int> id_order(all_edges.size());
        iota(id_order.begin(), id_order.end(), 0);
        if (!is_good_order(n_tot, all_edges, id_order)) {
            cerr << "FATAL: ADVERSARIAL VERIFICATION FAILED! Lemma 3B certificate produced a BAD labeling of G!\n";
            exit(1);
        }
    }
}

// Compute connected components of G2[W] — any split (W^-, W^+) satisfying (C1)
// must put each connected component of G2[W] entirely on one side!
static vector<uint32_t> get_W_components(int n, const vector<pair<int,int>>& edges, const vector<int>& W) {
    uint32_t W_mask = 0;
    for (int w : W) W_mask |= (1u << w);
    vector<vector<int>> adj(n);
    for (auto [u, v] : edges) {
        if (((W_mask >> u) & 1) && ((W_mask >> v) & 1)) {
            adj[u].push_back(v);
            adj[v].push_back(u);
        }
    }
    vector<bool> vis(n, false);
    vector<uint32_t> comps;
    for (int w : W) {
        if (vis[w]) continue;
        uint32_t cm = 0;
        queue<int> q; q.push(w); vis[w] = true;
        while (!q.empty()) {
            int u = q.front(); q.pop();
            cm |= (1u << u);
            for (int v : adj[u]) if (!vis[v]) { vis[v] = true; q.push(v); }
        }
        comps.push_back(cm);
    }
    return comps;
}

// Exact backtracking solver for Lemma 3B for a FIXED split (W_minus, W_plus).
struct Lemma3BSolver {
    int n, m;
    vector<pair<int,int>> edges;
    uint32_t W_minus, W_plus;
    vector<uint32_t> blocks_minus, blocks_plus;
    vector<uint32_t> v_plus_other;  // for u in bm_plus, mask of other vertices in bm_plus
    vector<uint32_t> edge_adj_mask;
    vector<int> sol_order;
    long long nodes_visited, max_nodes;
    bool timed_out;

    bool solve(int _n, const vector<pair<int,int>>& _edges, const vector<uint32_t>& blocks,
               uint32_t _W_minus, uint32_t _W_plus, long long _max_nodes = 3000000) {
        n = _n; edges = _edges; m = (int)edges.size();
        W_minus = _W_minus; W_plus = _W_plus;
        blocks_minus.clear(); blocks_plus.clear();
        v_plus_other.assign(n, 0);
        for (uint32_t bm : blocks) {
            uint32_t bm_m = bm & W_minus;
            uint32_t bm_p = bm & W_plus;
            if (__builtin_popcount(bm_m) >= 2) blocks_minus.push_back(bm_m);
            if (__builtin_popcount(bm_p) >= 2) {
                blocks_plus.push_back(bm_p);
                for (int v = 0; v < n; ++v)
                    if ((bm_p >> v) & 1) v_plus_other[v] = bm_p ^ (1u << v);
            }
        }
        edge_adj_mask.assign(m, 0);
        for (int i = 0; i < m; ++i)
            for (int j = 0; j < m; ++j)
                if (i != j && (edges[i].first == edges[j].first || edges[i].first == edges[j].second ||
                               edges[i].second == edges[j].first || edges[i].second == edges[j].second))
                    edge_adj_mask[i] |= (1u << j);

        nodes_visited = 0; max_nodes = _max_nodes; timed_out = false;
        sol_order.assign(m, -1);
        uint32_t R[32];
        for (int i = 0; i < n; ++i) R[i] = (1u << i);
        // Check initial state (e.g. W_minus & W_plus == 0)
        if (W_minus & W_plus) return false;
        return dfs(0, 0u, -1, R);
    }

    inline bool violates_after_edge(int a, int b, const uint32_t* R) const {
        // Check if adding edge (a,b) NOW violates good, (C1), (C2'), or (C3')!
        // Note: good, (C1), (C2'), (C3') are ALL monotone-downward in R[u]!
        // Wait: if R[u] already violates it before adding more edges, it will STILL violate it later!
        // Specifically, adding edge (a,b) adds b to R[u] whenever a in R[u], and a to R[u] whenever b in R[u].
        for (int u = 0; u < n; ++u) {
            uint32_t ru = R[u];
            bool ha = (ru >> a) & 1;
            bool hb = (ru >> b) & 1;
            if (ha && hb) return true; // not good
            if (ha) {
                // b will be added to R[u]
                if (((W_minus >> u) & 1) && ((W_plus >> b) & 1)) return true; // (C1)
                if (ru & v_plus_other[b]) return true; // (C3')
            } else if (hb) {
                // a will be added to R[u]
                if (((W_minus >> u) & 1) && ((W_plus >> a) & 1)) return true; // (C1)
                if (ru & v_plus_other[a]) return true; // (C3')
            }
        }
        // Check (C2') for vertices a and b:
        // For each bm_m in blocks_minus:
        //   if some w in bm_m already reaches b, AND some w' in bm_m reaches a (so will reach b), violation!
        for (uint32_t bm_m : blocks_minus) {
            int reach_a = 0, reach_b = 0;
            for (uint32_t t = bm_m; t; t &= t - 1) {
                int w = __builtin_ctz(t);
                if ((R[w] >> a) & 1) reach_a++;
                if ((R[w] >> b) & 1) reach_b++;
            }
            if (reach_a >= 1 && reach_b >= 1) return true; // both a and b will be reached by >= 2 in bm_m!
        }
        return false;
    }

    bool dfs(int depth, uint32_t used_mask, int prev_e, const uint32_t* R) {
        if (depth == m) return true;
        nodes_visited++;
        if (nodes_visited > max_nodes) { timed_out = true; return false; }

        uint32_t unused = ((1u << m) - 1u) ^ used_mask;
        // Forward checking: EVERY remaining edge MUST still be addable without immediate violation!
        for (uint32_t tmp = unused; tmp; tmp &= tmp - 1) {
            int e = __builtin_ctz(tmp);
            if (violates_after_edge(edges[e].first, edges[e].second, R)) return false;
        }

        uint32_t prev_adj = (prev_e >= 0) ? edge_adj_mask[prev_e] : 0u;
        for (uint32_t tmp = unused; tmp; tmp &= tmp - 1) {
            int e = __builtin_ctz(tmp);
            if (prev_e >= 0 && e < prev_e && !((prev_adj >> e) & 1)) continue;
            int a = edges[e].first, b = edges[e].second;
            uint32_t newR[32];
            for (int u = 0; u < n; ++u) {
                uint32_t ru = R[u];
                if ((ru >> a) & 1) ru |= (1u << b);
                else if ((ru >> b) & 1) ru |= (1u << a);
                newR[u] = ru;
            }
            sol_order[depth] = e;
            if (dfs(depth + 1, used_mask | (1u << e), e, newR)) return true;
            if (timed_out) return false;
        }
        return false;
    }
};

// Solve Lemma 3B by trying all valid component splits (W^-, W^+) of G2[W].
// Returns true if SAT (and fills out_order, out_Wm, out_Wp).
// Note: by time-reversal symmetry, (W^-, W^+) and (W^+, W^-) are equivalent, so we fix comp 0 in W^+!
static bool solve_lemma3b(
    int n, const vector<pair<int,int>>& edges, const vector<int>& W,
    const vector<uint32_t>& blocks, bool block_level_only,
    vector<int>& out_order, uint32_t& out_Wm, uint32_t& out_Wp, bool& timed_out
) {
    timed_out = false;
    auto comps = get_W_components(n, edges, W);
    int k = (int)comps.size();
    uint32_t W_all = 0;
    for (int w : W) W_all |= (1u << w);

    // Try pure Lemma 3 first (mask = 0 => W^- = 0, W^+ = W_all)
    // Then try all non-trivial splits with comp 0 in W^+ (bit 0 = 0).
    int num_masks = 1 << (k - 1);
    for (int m_idx = 0; m_idx < num_masks; ++m_idx) {
        uint32_t Wm = 0;
        for (int c = 1; c < k; ++c) {
            if ((m_idx >> (c - 1)) & 1) Wm |= comps[c];
        }
        uint32_t Wp = W_all ^ Wm;
        if (block_level_only) {
            bool split_block = false;
            for (uint32_t bm : blocks) {
                if ((bm & Wm) && (bm & Wp)) { split_block = true; break; }
            }
            if (split_block) continue;
        }
        Lemma3BSolver solver;
        bool ok = solver.solve(n, edges, blocks, Wm, Wp);
        if (ok) {
            out_order = solver.sol_order;
            out_Wm = Wm; out_Wp = Wp;
            assert(check_l3b_conditions(n, edges, out_order, blocks, Wm, Wp));
            return true;
        }
        if (solver.timed_out) timed_out = true;
    }
    return false;
}

// Partition generator (non-crossing, dist >= 3)
struct Partition { vector<uint32_t> blocks; };

static void gen_nc_partitions(
    const vector<int>& W, const vector<int>& W_outer_pos,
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
    int v = W[idx], v_opos = W_outer_pos[idx];
    blocks_pos.push_back({idx});
    gen_nc_partitions(W, W_outer_pos, chords_idx, dist, idx + 1, blocks_pos, out);
    blocks_pos.pop_back();
    for (int b = 0; b < (int)blocks_pos.size(); ++b) {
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
        gen_nc_partitions(W, W_outer_pos, chords_idx, dist, idx + 1, blocks_pos, out);
        blocks_pos[b].pop_back();
    }
}

static void gen_chord_sets(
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

static void test_island(const string& name, int n, const vector<pair<int,int>>& base_edges,
                        const vector<int>& base_ext, const vector<int>& outer_order, bool include_chords = true) {
    cout << "==========================================================\n";
    cout << "Testing: " << name << " (n=" << n << ", m=" << base_edges.size() << ")\n";
    vector<int> active_outer;
    for (int v : outer_order) if (base_ext[v] > 0) active_outer.push_back(v);

    auto base_comps = get_W_components(n, base_edges, active_outer);
    cout << "  Base G2[W] components (" << base_comps.size() << "):";
    for (uint32_t cm : base_comps) {
        cout << " {";
        for (int v = 0; v < n; ++v) if ((cm >> v) & 1) cout << v << ",";
        cout << "}";
    }
    cout << "\n";

    vector<tuple<vector<pair<int,int>>, vector<int>, vector<pair<int,int>>>> chord_sets;
    if (include_chords) {
        vector<pair<int,int>> cur_chords;
        vector<int> cur_ext = base_ext;
        vector<pair<int,int>> cur_edges = base_edges;
        gen_chord_sets(n, active_outer, 0, cur_chords, cur_ext, cur_edges, chord_sets);
    } else {
        chord_sets.push_back({base_edges, base_ext, {}});
    }

    int tot = 0, l3_sat = 0, l3b_blk_sat = 0, l3b_edge_sat = 0, unsat = 0, to = 0;
    bool verified_one_split = false;

    for (size_t ci = 0; ci < chord_sets.size(); ++ci) {
        auto& [es, rem_ext, chords_idx] = chord_sets[ci];
        auto dist = all_pairs_dist(n, es);
        vector<int> W, W_pos;
        for (int i = 0; i < (int)active_outer.size(); ++i)
            if (rem_ext[active_outer[i]] > 0) { W.push_back(active_outer[i]); W_pos.push_back(i); }
        vector<Partition> parts;
        vector<vector<int>> bp;
        gen_nc_partitions(W, W_pos, chords_idx, dist, 0, bp, parts);

        for (const auto& p : parts) {
            tot++;
            uint32_t W_all = 0;
            for (int w : W) W_all |= (1u << w);

            // 1. Try pure Lemma 3
            Lemma3BSolver l3;
            if (l3.solve(n, es, p.blocks, 0u, W_all)) {
                l3_sat++;
                l3b_blk_sat++;
                l3b_edge_sat++;
                continue;
            }
            // 2. Pure Lemma 3 failed! Try Block-Level Lemma 3B
            vector<int> ord; uint32_t Wm = 0, Wp = 0; bool is_to = false;
            bool blk_ok = solve_lemma3b(n, es, W, p.blocks, true, ord, Wm, Wp, is_to);
            if (blk_ok) {
                l3b_blk_sat++;
                l3b_edge_sat++;
                cout << "  [KILLED BY BLOCK-L3B] ci=" << ci << " blocks:";
                for (uint32_t bm : p.blocks) {
                    cout << " {"; for (int v = 0; v < n; ++v) if ((bm >> v) & 1) cout << v << ","; cout << "}";
                }
                cout << " | W-={"; for (int v = 0; v < n; ++v) if ((Wm >> v) & 1) cout << v << ","; cout << "}\n";
                adversarial_verify(n, es, ord, W, p.blocks, Wm, Wp, 300);
                verified_one_split = true;
                continue;
            }
            // 3. Try Edge-Split Lemma 3B
            bool edge_ok = solve_lemma3b(n, es, W, p.blocks, false, ord, Wm, Wp, is_to);
            if (edge_ok) {
                l3b_edge_sat++;
                cout << "  [KILLED BY EDGE-SPLIT-L3B] ci=" << ci << " blocks:";
                for (uint32_t bm : p.blocks) {
                    cout << " {"; for (int v = 0; v < n; ++v) if ((bm >> v) & 1) cout << v << ","; cout << "}";
                }
                cout << " | W-={"; for (int v = 0; v < n; ++v) if ((Wm >> v) & 1) cout << v << ","; cout << "}\n";
                adversarial_verify(n, es, ord, W, p.blocks, Wm, Wp, 300);
                verified_one_split = true;
                continue;
            }
            if (is_to) to++;
            else {
                unsat++;
                if (unsat <= 5) {
                    cout << "  [STILL UNSAT] ci=" << ci << " (+chords=" << chords_idx.size() << ") blocks:";
                    for (uint32_t bm : p.blocks) {
                        cout << " {"; for (int v = 0; v < n; ++v) if ((bm >> v) & 1) cout << v << ","; cout << "}";
                    }
                    cout << "\n";
                }
            }
        }
    }
    cout << "  Chord sets=" << chord_sets.size() << " | Total=" << tot
         << " | L3=" << l3_sat << " | Block-L3B=" << l3b_blk_sat
         << " | Edge-L3B=" << l3b_edge_sat << " | UNSAT=" << unsat << " | TO=" << to << "\n";
    if (verified_one_split) cout << "  [Adversarial brute-force check on Edge-Split L3B certificates: PASSED 300/300 each]\n";
    if (unsat == 0 && to == 0) cout << "  >>> 100% REDUCIBLE BY EDGE-SPLIT LEMMA 3B! <<<\n";
}

int main() {
    // 1. Bottleneck 2b: two opposite (4,3^4)-5-faces at 4-vertex (0)
    test_island("Bottleneck 2b: two opposite (4,3^4)-5-faces", 9,
        {{0,1},{1,2},{2,3},{3,4},{4,0},{0,5},{5,6},{6,7},{7,8},{8,0}},
        {0, 1,1,1,1, 1,1,1,1},
        {1,2,3,4, 5,6,7,8}, true);

    // 2. D4a: (4,4,2,4,2) + extra deg2 at each 4v
    // 0=v1(1), 1=v2(1), 2=u2(0), 3=w(1), 4=u1(0), 5=u1'(1), 6=u2'(1), 7=w'(1)
    test_island("D4a: (4,4,2,4,2) + extra deg2 at each 4v", 8,
        {{0,1},{1,2},{2,3},{3,4},{4,0},{0,5},{1,6},{3,7}},
        {1, 1, 0, 1, 0, 1, 1, 1},
        {0, 5, 1, 6, 3, 7}, true);

    // 3. D4c: (4,2,4,3,3) + extra deg2 at both 4v
    // 0=v1(1), 1=u1(0), 2=v2(1), 3=b2(1), 4=b1(1), 5=u1'(1), 6=u2'(1)
    test_island("D4c: (4,2,4,3,3) + extra deg2 at both 4v", 7,
        {{0,1},{1,2},{2,3},{3,4},{4,0},{0,5},{2,6}},
        {1, 0, 1, 1, 1, 1, 1},
        {0, 5, 2, 6, 3, 4}, true);

    // 4. Sea 2: (4,3^4)-5-face adj (4,3^5)-6-face sharing (4,3)-edge
    // F1: 0-1-2-3-4-0, F2: 0-4-5-6-7-8-0 (deg: 0 is 4-vtx -> ext 1; 4 is 3-vtx -> ext 0; rest 3-vtx -> ext 1)
    test_island("Sea 2: (4,3^4)-5-face adj (4,3^5)-6-face", 9,
        {{0,1},{1,2},{2,3},{3,4},{4,0},{4,5},{5,6},{6,7},{7,8},{8,0}},
        {1, 1,1,1, 0, 1,1,1,1},
        {0, 1,2,3, 5,6,7,8}, true);

    return 0;
}
