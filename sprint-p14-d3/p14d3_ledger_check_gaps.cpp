// p14d3_ledger_check_gaps.cpp
// Exhaustive ALL-CHORDS check (L3 + L3B + L3C) of partially-verified or unchecked
// 1-island configurations from sprint-p14/ and our Form-2 ledger audit:
//   1. R16b: (4,3^4)-5-face OPPOSITE (4,3^5)-6-face at 4-vtx (n=10, m=11) [ALL CHORDS]
//   2. R17:  Two adjacent (4,3^5)-6-faces sharing (4,3)-edge (n=10, m=11) [ALL CHORDS]
//   3. H12-6face-end: (3,3)-edge with 3 Cairo + 1 end 6-face (n=13, m=16) [ALL CHORDS]
//   4. Bottleneck 2a-i: (4,3^4) adj (4,4,3,3,3) sharing (4,3)-edge (n=7, m=7) [ALL CHORDS]
//   5. A2a: (4,4,4,3,3) + two (4,3^4) + (4,4,3,3,3) (n=14, m=17) [ALL CHORDS]
//   6. Crowded (4,4,3,4,3) + two (4,3^4) at 3-vtx + (4,4,3,3,3) (n=13, m=16) [ALL CHORDS]
//   7. (3^8)-8-face (n=8, m=8) [ALL CHORDS]
//   8. (3^9)-9-face (n=9, m=9) [ALL CHORDS]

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

static bool check_l3b_conditions(
    int n, const vector<pair<int,int>>& edges, const vector<int>& order,
    const vector<uint32_t>& blocks, uint32_t W_minus, uint32_t W_plus
) {
    uint32_t R[32];
    if (!is_good_order(n, edges, order, R)) return false;
    for (int w = 0; w < n; ++w)
        if (((W_minus >> w) & 1) && (R[w] & W_plus)) return false;
    for (uint32_t bm : blocks) {
        uint32_t bm_m = bm & W_minus, bm_p = bm & W_plus;
        if (__builtin_popcount(bm_m) >= 2) {
            for (int v = 0; v < n; ++v) {
                int cnt = 0;
                for (uint32_t t = bm_m; t; t &= t - 1)
                    if ((R[__builtin_ctz(t)] >> v) & 1) if (++cnt >= 2) return false;
            }
        }
        if (__builtin_popcount(bm_p) >= 2) {
            for (int u = 0; u < n; ++u)
                if (__builtin_popcount(R[u] & bm_p) >= 2) return false;
        }
    }
    return true;
}

static bool check_l3c_split(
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
    for (int v = 0; v < n; ++v) {
        int cnt = 0;
        for (uint32_t t = W_mask; t; t &= t - 1)
            if ((Rpp[__builtin_ctz(t)] >> v) & 1) if (++cnt >= 2) return false;
    }
    for (uint32_t bm : blocks)
        for (int u = 0; u < n; ++u)
            if (__builtin_popcount(R0[u] & bm) >= 2) return false;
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
                if (forb) must_before[j][i] = true;
            }
        }
        vector<int> indeg(k, 0);
        for (int i = 0; i < k; ++i)
            for (int j = 0; j < k; ++j)
                if (must_before[i][j]) indeg[j]++;
        queue<int> q;
        for (int i = 0; i < k; ++i) if (indeg[i] == 0) q.push(i);
        int vis_cnt = 0;
        while (!q.empty()) {
            int x = q.front(); q.pop(); vis_cnt++;
            for (int j = 0; j < k; ++j)
                if (must_before[x][j] && --indeg[j] == 0) q.push(j);
        }
        if (vis_cnt < k) return false;
    }
    return true;
}

static bool sa_solve_l3(int n, const vector<pair<int,int>>& edges, const vector<uint32_t>& blocks,
                        vector<int>& out_order, int seed) {
    int m = (int)edges.size();
    vector<int> perm(m); iota(perm.begin(), perm.end(), 0);
    mt19937 rng(seed);
    auto eval = [&](const vector<int>& ord) {
        uint32_t R[32];
        for (int i = 0; i < n; ++i) R[i] = (1u << i);
        int err = 0;
        for (int e : ord) {
            int a = edges[e].first, b = edges[e].second;
            for (int u = 0; u < n; ++u) if (((R[u] >> a) & 1) && ((R[u] >> b) & 1)) err += 10;
            for (int u = 0; u < n; ++u) {
                if ((R[u] >> a) & 1) R[u] |= (1u << b);
                else if ((R[u] >> b) & 1) R[u] |= (1u << a);
            }
        }
        for (uint32_t bm : blocks)
            for (int u = 0; u < n; ++u) {
                int c = __builtin_popcount(R[u] & bm);
                if (c >= 2) err += (c - 1);
            }
        return err;
    };
    for (int restart = 0; restart < 40; ++restart) {
        shuffle(perm.begin(), perm.end(), rng);
        int ce = eval(perm);
        if (ce == 0) { out_order = perm; return true; }
        for (int step = 0; step < 3000; ++step) {
            int i = rng() % m, j = rng() % m;
            if (i == j) continue;
            swap(perm[i], perm[j]);
            int ne = eval(perm);
            if (ne == 0) { out_order = perm; return true; }
            if (ne <= ce || (rng() % 100) < 5) ce = ne;
            else swap(perm[i], perm[j]);
        }
    }
    return false;
}

static bool sa_solve_l3b(int n, const vector<pair<int,int>>& edges, const vector<int>& W,
                         const vector<uint32_t>& blocks, vector<int>& out_order, uint32_t& out_Wm, int seed) {
    int m = (int)edges.size();
    uint32_t W_all = 0;
    for (int w : W) W_all |= (1u << w);
    mt19937 rng(seed);
    vector<int> perm(m); iota(perm.begin(), perm.end(), 0);
    for (int split_try = 0; split_try < 48; ++split_try) {
        uint32_t Wm = 0;
        for (int w : W) if (rng() & 1) Wm |= (1u << w);
        uint32_t Wp = W_all ^ Wm;
        if (Wm == 0 || Wp == 0) continue;
        auto eval = [&](const vector<int>& ord) {
            uint32_t R[32];
            for (int i = 0; i < n; ++i) R[i] = (1u << i);
            int err = 0;
            for (int e : ord) {
                int a = edges[e].first, b = edges[e].second;
                for (int u = 0; u < n; ++u) if (((R[u] >> a) & 1) && ((R[u] >> b) & 1)) err += 10;
                for (int u = 0; u < n; ++u) {
                    if ((R[u] >> a) & 1) R[u] |= (1u << b);
                    else if ((R[u] >> b) & 1) R[u] |= (1u << a);
                }
            }
            for (int w = 0; w < n; ++w)
                if (((Wm >> w) & 1) && (R[w] & Wp)) err += 5;
            for (uint32_t bm : blocks) {
                uint32_t bm_m = bm & Wm, bm_p = bm & Wp;
                if (__builtin_popcount(bm_m) >= 2)
                    for (int v = 0; v < n; ++v) {
                        int cnt = 0;
                        for (uint32_t t = bm_m; t; t &= t - 1) if ((R[__builtin_ctz(t)] >> v) & 1) cnt++;
                        if (cnt >= 2) err += (cnt - 1);
                    }
                if (__builtin_popcount(bm_p) >= 2)
                    for (int u = 0; u < n; ++u) {
                        int cnt = __builtin_popcount(R[u] & bm_p);
                        if (cnt >= 2) err += (cnt - 1);
                    }
            }
            return err;
        };
        for (int restart = 0; restart < 12; ++restart) {
            shuffle(perm.begin(), perm.end(), rng);
            int ce = eval(perm);
            if (ce == 0 && check_l3b_conditions(n, edges, perm, blocks, Wm, Wp)) {
                out_order = perm; out_Wm = Wm; return true;
            }
            for (int step = 0; step < 2500; ++step) {
                int i = rng() % m, j = rng() % m;
                if (i == j) continue;
                swap(perm[i], perm[j]);
                int ne = eval(perm);
                if (ne == 0 && check_l3b_conditions(n, edges, perm, blocks, Wm, Wp)) {
                    out_order = perm; out_Wm = Wm; return true;
                }
                if (ne <= ce || (rng() % 100) < 5) ce = ne;
                else swap(perm[i], perm[j]);
            }
        }
    }
    return false;
}

static bool sa_solve_l3c(int n, const vector<pair<int,int>>& edges, const vector<int>& W,
                         const vector<uint32_t>& blocks, vector<int>& out_order, int& out_split, int seed) {
    int m = (int)edges.size();
    uint32_t W_mask = 0;
    for (int w : W) W_mask |= (1u << w);
    mt19937 rng(seed);
    vector<int> perm(m); iota(perm.begin(), perm.end(), 0);
    for (int split = max(1, m - 4); split < m; ++split) {
        for (int trial = 0; trial < 3000; ++trial) {
            shuffle(perm.begin(), perm.end(), rng);
            if (check_l3c_split(n, edges, perm, split, W_mask, blocks)) {
                out_order = perm; out_split = split; return true;
            }
        }
    }
    return false;
}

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

static void test_1island_full(const string& name, int n, const vector<pair<int,int>>& base_edges,
                              const vector<int>& deg_G, const vector<int>& outer_order,
                              bool include_chords = true, uint32_t forced_mask = 0) {
    auto t0 = chrono::steady_clock::now();
    cout << "==========================================================\n";
    cout << "Testing: " << name << " (n=" << n << ", m=" << base_edges.size() << ")\n";
    vector<int> deg_H(n, 0);
    for (auto [u, v] : base_edges) { deg_H[u]++; deg_H[v]++; }
    vector<int> base_ext(n, 0);
    for (int v = 0; v < n; ++v) {
        base_ext[v] = deg_G[v] - deg_H[v];
        if (base_ext[v] < 0 || base_ext[v] > 1) {
            cout << "  ERROR: v=" << v << " ext_deg=" << base_ext[v] << "\n";
            return;
        }
    }
    vector<int> active_outer;
    for (int v : outer_order) if (base_ext[v] > 0) active_outer.push_back(v);

    vector<tuple<vector<pair<int,int>>, vector<int>, vector<pair<int,int>>>> chord_sets;
    if (include_chords) {
        vector<pair<int,int>> cur_chords;
        vector<int> cur_ext = base_ext;
        vector<pair<int,int>> cur_edges = base_edges;
        gen_chord_sets(n, active_outer, 0, cur_chords, cur_ext, cur_edges, chord_sets);
    } else {
        chord_sets.push_back({base_edges, base_ext, {}});
    }

    int tot = 0, l3_ok = 0, l3b_ok = 0, l3c_ok = 0, fail = 0;
    for (size_t ci = 0; ci < chord_sets.size(); ++ci) {
        auto& [es, rem_ext, chords_idx] = chord_sets[ci];
        auto dist = all_pairs_dist(n, es);
        vector<int> W, W_pos;
        for (int i = 0; i < (int)active_outer.size(); ++i)
            if (rem_ext[active_outer[i]] > 0) { W.push_back(active_outer[i]); W_pos.push_back(i); }
        vector<Partition> parts;
        vector<vector<int>> bp;
        gen_nc_partitions(W, W_pos, chords_idx, dist, 0, bp, parts);
        vector<vector<int>> cache;
        for (const auto& p : parts) {
            if (forced_mask != 0) {
                bool has_forced = false;
                for (uint32_t bm : p.blocks) if ((bm & forced_mask) == forced_mask) has_forced = true;
                if (!has_forced) continue;
            }
            tot++;
            bool ok = false;
            for (const auto& sol : cache)
                if (check_l3b_conditions(n, es, sol, p.blocks, 0u, (1u << n) - 1)) { ok = true; break; }
            if (ok) { l3_ok++; continue; }
            vector<int> sol;
            if (sa_solve_l3(n, es, p.blocks, sol, 100 + tot)) { cache.push_back(sol); l3_ok++; continue; }
            uint32_t Wm = 0;
            if (sa_solve_l3b(n, es, W, p.blocks, sol, Wm, 2000 + tot)) { l3b_ok++; continue; }
            int sp = 0;
            if (sa_solve_l3c(n, es, W, p.blocks, sol, sp, 5000 + tot)) { l3c_ok++; continue; }
            fail++;
            if (fail <= 5) {
                cout << "  [FAIL] ci=" << ci << " (+chords=" << chords_idx.size() << ") blocks:";
                for (uint32_t bm : p.blocks) {
                    cout << " {";
                    for (int v = 0; v < n; ++v) if ((bm >> v) & 1) cout << v << ",";
                    cout << "}";
                }
                cout << "\n";
            }
        }
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "  Chord sets=" << chord_sets.size() << " | Total=" << tot
         << " | L3=" << l3_ok << " L3B=" << l3b_ok << " L3C=" << l3c_ok << " FAIL=" << fail
         << " (" << sec << "s)\n";
    if (fail == 0) cout << "  >>> 100% VERIFIED REDUCIBLE (L3 + L3B + L3C)! <<<\n";
}

int main() {
    // 1. R16b: (4,3^4) OPPOSITE (4,3^5)-6-face at 4-vtx (n=10, m=11) [ALL CHORDS]
    // Note: vertex 0 has deg_G=4, deg_H=4 => ext=0. Outer vertices: 1..4 on one side, 5..9 on other!
    // Wait: vertex 0 sits between 1 and 4, and between 5 and 9, so planar outer order is 1,2,3,4, 5,6,7,8,9?
    // Wait: 0 has ext=0, so the outer boundary is a figure-8 at 0: 0-1-2-3-4-0 and 0-5-6-7-8-9-0!
    // In cyclic order around the plane, the two loops don't cross, so {1,2,3,4, 5,6,7,8,9} is exact outer order!
    test_1island_full("R16b: (4,3^4) OPPOSITE (4,3^5)-6-face [ALL CHORDS]", 10,
        {{0,1},{1,2},{2,3},{3,4},{4,0},{0,5},{5,6},{6,7},{7,8},{8,9},{9,0}},
        {4, 3,3,3,3, 3,3,3,3,3},
        {1,2,3,4, 5,6,7,8,9}, true);

    // 2. R17: Two adjacent (4,3^5)-6-faces sharing (4,3)-edge (n=10, m=11) [ALL CHORDS]
    test_1island_full("R17: Two adjacent (4,3^5)-6-faces [ALL CHORDS]", 10,
        {{0,1},{1,2},{2,3},{3,4},{4,5},{5,0},{5,6},{6,7},{7,8},{8,9},{9,0}},
        {4, 3,3,3,3,3, 3,3,3,3},
        {0,1,2,3,4,6,7,8,9}, true);

    // 3. H12-6face-end: (3,3)-edge with 3 Cairo + 1 end 6-face (n=13, m=16) [ALL CHORDS]
    test_1island_full("H12-6face-end [ALL CHORDS]", 13,
        {{0,1}, {0,2}, {0,5}, {1,7}, {1,10},
         {2,3}, {3,12}, {12,4}, {4,5}, {5,6}, {6,7}, {7,8}, {8,9}, {9,10}, {10,11}, {11,2}},
        {3, 3, 4, 3, 3, 4, 3, 4, 3, 3, 4, 3, 3},
        {2, 3, 12, 4, 5, 6, 7, 8, 9, 10, 11}, true);

    // 4. Bottleneck 2a-i: (4,3^4) adj (4,4,3,3,3) sharing (4,3)-edge, forced block {0,6} (n=7, m=7)
    test_1island_full("Bottleneck 2a-i: (4,3^4) adj (4,4,3,3,3) [forced {0,6}, ALL CHORDS]", 7,
        {{0,1},{0,2},{2,3},{3,4},{4,1},{1,5},{5,6}},
        {4, 3, 3, 3, 3, 3, 3},
        {0, 2, 3, 4, 5, 6}, true, (1u<<0)|(1u<<6));

    // 5. A2a: (4,4,4,3,3) + two (4,3^4) + (4,4,3,3,3) (n=14, m=17) [ALL CHORDS]
    test_1island_full("A2a: (4,4,4,3,3) + two (4,3^4) + (4,4,3,3,3) [ALL CHORDS]", 14,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {3,5},{5,6},{6,7},{7,2},
         {0,8},{8,9},{9,10},{10,4},
         {1,11},{11,12},{12,13},{13,0}},
        {4, 4, 4, 3, 3, 3,3,3, 3,3,3, 3,3,3},
        {1, 2, 7, 6, 5, 10, 9, 8, 13, 12, 11}, true);

    // 6. Crowded (4,4,3,4,3) + two (4,3^4) at 3-vtx + (4,4,3,3,3) (n=13, m=16) [ALL CHORDS]
    test_1island_full("Crowded (4,4,3,4,3) + two (4,3^4) + (4,4,3,3,3) [ALL CHORDS]", 13,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {2,5},{5,6},{6,7},{7,1},
         {5,8},{8,9},{9,3},
         {1,10},{10,11},{11,12},{12,0}},
        {4, 4, 3, 4, 3, 3, 3,3, 3,3, 3,3,3},
        {0, 12, 11, 10, 7, 6, 8, 9, 3, 4}, true);

    // 7. (3^8)-8-face and (3^9)-9-face [ALL CHORDS]
    test_1island_full("(3^8)-8-face [ALL CHORDS]", 8,
        {{0,1},{1,2},{2,3},{3,4},{4,5},{5,6},{6,7},{7,0}},
        {3,3,3,3,3,3,3,3}, {0,1,2,3,4,5,6,7}, true);
    test_1island_full("(3^9)-9-face [ALL CHORDS]", 9,
        {{0,1},{1,2},{2,3},{3,4},{4,5},{5,6},{6,7},{7,8},{8,0}},
        {3,3,3,3,3,3,3,3,3}, {0,1,2,3,4,5,6,7,8}, true);

    return 0;
}
