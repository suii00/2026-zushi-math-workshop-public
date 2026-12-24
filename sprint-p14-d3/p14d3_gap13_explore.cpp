// p14d3_gap13_explore.cpp
// Exhaustive exploration of Gap 1 (1a-1d) and Gap 3 under:
//   - L3 / L3B / L3C (1-island)
//   - Type-2 Absorption & Candidate A (5-band Edge-Split Type-2 Absorption)
// Checking both standard embeddings and homomorphic vertex identifications (e.g. 8=11, 9=10).

#include <iostream>
#include <vector>
#include <string>
#include <algorithm>
#include <numeric>
#include <queue>
#include <random>
#include <functional>
#include <cstdint>
#include <chrono>
#include <tuple>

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
                        vector<int>& out_order, uint64_t seed) {
    int m = (int)edges.size();
    vector<int> perm(m); iota(perm.begin(), perm.end(), 0);
    mt19937_64 rng(seed);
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
    for (int r = 0; r < 30; ++r) {
        shuffle(perm.begin(), perm.end(), rng);
        int ce = eval(perm);
        if (ce == 0) { out_order = perm; return true; }
        for (int s = 0; s < 3000; ++s) {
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
                         const vector<uint32_t>& blocks, vector<int>& out_order, uint32_t& out_Wm, uint64_t seed) {
    int m = (int)edges.size();
    uint32_t W_all = 0;
    for (int w : W) W_all |= (1u << w);
    mt19937_64 rng(seed);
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
        for (int r = 0; r < 12; ++r) {
            shuffle(perm.begin(), perm.end(), rng);
            int ce = eval(perm);
            if (ce == 0 && check_l3b_conditions(n, edges, perm, blocks, Wm, Wp)) { out_order = perm; out_Wm = Wm; return true; }
            for (int s = 0; s < 2500; ++s) {
                int i = rng() % m, j = rng() % m;
                if (i == j) continue;
                swap(perm[i], perm[j]);
                int ne = eval(perm);
                if (ne == 0 && check_l3b_conditions(n, edges, perm, blocks, Wm, Wp)) { out_order = perm; out_Wm = Wm; return true; }
                if (ne <= ce || (rng() % 100) < 5) ce = ne;
                else swap(perm[i], perm[j]);
            }
        }
    }
    return false;
}

static bool sa_solve_l3c(int n, const vector<pair<int,int>>& edges, const vector<int>& W,
                         const vector<uint32_t>& blocks, vector<int>& out_order, int& out_split, uint64_t seed) {
    int m = (int)edges.size();
    uint32_t W_mask = 0;
    for (int w : W) W_mask |= (1u << w);
    mt19937_64 rng(seed);
    vector<int> perm(m); iota(perm.begin(), perm.end(), 0);
    for (int split = max(1, m - 4); split < m; ++split) {
        for (int trial = 0; trial < 3000; ++trial) {
            shuffle(perm.begin(), perm.end(), rng);
            if (check_l3c_split(n, edges, perm, split, W_mask, blocks)) { out_order = perm; out_split = split; return true; }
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

static void inspect_structure(const string& name, int n, const vector<pair<int,int>>& edges, const vector<int>& deg_G) {
    vector<int> deg_H(n, 0);
    for (auto [u, v] : edges) { deg_H[u]++; deg_H[v]++; }
    vector<int> type(n, 0);
    cout << "--- " << name << " (n=" << n << ", m=" << edges.size() << ") ---\n";
    int t12 = 0, t22 = 0;
    for (int v = 0; v < n; ++v) {
        type[v] = deg_G[v] - deg_H[v];
        if (type[v] > 0) cout << "  v=" << v << " deg_G=" << deg_G[v] << " deg_H=" << deg_H[v] << " ext=" << type[v] << "\n";
    }
    auto dist = all_pairs_dist(n, edges);
    for (auto [u, v] : edges) {
        if ((type[u] == 1 && type[v] >= 2) || (type[v] == 1 && type[u] >= 2)) {
            cout << "  T1-T2 edge: " << u << "(t" << type[u] << ")-" << v << "(t" << type[v] << ")\n";
            t12++;
        }
        if (type[u] >= 2 && type[v] >= 2) {
            cout << "  T2-T2 edge: " << u << "-" << v << "\n";
            t22++;
        }
    }
    for (int u = 0; u < n; ++u) if (type[u] >= 2)
        for (int v = u + 1; v < n; ++v) if (type[v] >= 2 && dist[u][v] == 2)
            cout << "  T2-T0-T2 dist 2: " << u << "-" << v << "\n";
    if (t12 == 0 && t22 == 0) cout << "  [CLEAN: NO T1-T2, NO T2-T2]\n";
}

static void test_1island_full(const string& name, int n, const vector<pair<int,int>>& base_edges,
                              const vector<int>& deg_G, const vector<int>& outer_order, bool include_chords = true) {
    auto t0 = chrono::steady_clock::now();
    cout << "==========================================================\n";
    cout << "1-island test: " << name << " (n=" << n << ", m=" << base_edges.size() << ")\n";
    vector<int> deg_H(n, 0);
    for (auto [u, v] : base_edges) { deg_H[u]++; deg_H[v]++; }
    vector<int> base_ext(n, 0);
    for (int v = 0; v < n; ++v) {
        base_ext[v] = deg_G[v] - deg_H[v];
        if (base_ext[v] < 0 || base_ext[v] > 1) {
            cout << "  NOT a 1-island at v=" << v << " (ext=" << base_ext[v] << ")\n";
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
        }
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "  Chord sets=" << chord_sets.size() << " | Total=" << tot
         << " | L3=" << l3_ok << " L3B=" << l3b_ok << " L3C=" << l3c_ok << " FAIL=" << fail
         << " (" << sec << "s)\n";
}

int main() {
    // 1. Homomorphic 8=11 in Placement 2a + F_L=(4,3,4,4,3) + F_R=(4,3^4):
    //    F1=(0,1,2,3,4) [d0=4], F2=(1,2,5,6,7) [d7=4], FL=(0,1,7,8,9) [d8=4,d9=3], FR=(3,2,5,10,8) [d10=3]
    //    Vertices: 0..10 (11v). Check if pure 1-island!
    inspect_structure("1a-homo (8=11, d8=4, d9=3, d10=3)", 11,
        {{0,1},{1,2},{2,3},{3,4},{4,0},{2,5},{5,6},{6,7},{7,1},
         {7,8},{8,9},{9,0},{3,8},{8,10},{10,5}},
        {4, 3, 3, 3, 3, 3, 3, 4, 4, 3, 3});
    test_1island_full("1a-homo (8=11, d8=4, d9=3, d10=3)", 11,
        {{0,1},{1,2},{2,3},{3,4},{4,0},{2,5},{5,6},{6,7},{7,1},
         {7,8},{8,9},{9,0},{3,8},{8,10},{10,5}},
        {4, 3, 3, 3, 3, 3, 3, 4, 4, 3, 3},
        {0, 9, 8, 10, 5, 6, 7, 3, 4}, true); // Wait: 8 has deg_H=4, ext=0; outer order around {0,9,4,3,10,5,6,7}: 0,9,3? Wait: 0-9-8-3-4-0 is a cycle, 5-6-7-8-10-5 is a cycle!

    // 2. Homomorphic 8=11 in Placement 2b + FL=(0,1,7,8,9) [d8=4,d9=3] + FR=(3,2,5,10,8) [d10=3]:
    inspect_structure("1b-homo (8=11, d0=4,d5=4,d8=4)", 11,
        {{0,1},{1,2},{2,3},{3,4},{4,0},{2,5},{5,6},{6,7},{7,1},
         {7,8},{8,9},{9,0},{3,8},{8,10},{10,5}},
        {4, 3, 3, 3, 3, 4, 3, 3, 4, 3, 3});
    test_1island_full("1b-homo (8=11, d0=4,d5=4,d8=4)", 11,
        {{0,1},{1,2},{2,3},{3,4},{4,0},{2,5},{5,6},{6,7},{7,1},
         {7,8},{8,9},{9,0},{3,8},{8,10},{10,5}},
        {4, 3, 3, 3, 3, 4, 3, 3, 4, 3, 3},
        {0, 9, 4, 3, 10, 5, 6, 7}, true);

    // 3. Gap 3: F=(0,1,2,3,4) [d0=4] + 4 Cairo neighbors (leaving B on (2,3) unabsorbed!):
    //    N1=(0,1,5,6,7) on (0,1); N2=(1,2,8,9,5) on (1,2); N3=(3,4,10,11,12) on (3,4); N4=(4,0,7,13,10) on (4,0)
    //    Check degrees if all N1..N4 are (4,3,4,3,3):
    //      N1: d0=4 -> d5=4 (or d6=4)
    //      N2: d5=4 -> d8=4
    //      N4: d0=4 -> d10=4 (or d13=4)
    //      N3: d10=4 -> d12=4
    inspect_structure("Gap 3: H14 (B on (2,3), d5=d10=4, d8=d12=4)", 14,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {1,5},{5,6},{6,7},{7,0},
         {2,8},{8,9},{9,5},
         {4,10},{10,11},{11,12},{12,3},
         {7,13},{13,10}},
        {4, 3, 3, 3, 3, 4, 3, 3, 4, 3, 4, 3, 4, 3});

    // What if in Gap 3, B is on (0,1), and N1..N4 are on (1,2), (2,3), (3,4), (4,0)?
    // N1=(1,2,5,6,7), N2=(2,3,8,9,5), N3=(3,4,10,11,8), N4=(4,0,12,13,10):
    // Check: if deg(5)=4, deg(8)=4, deg(10)=4, then:
    //   N4=(4,0,12,13,10) has d0=4, d10=4 -> (4,3,4,3,3)!!
    //   N3=(3,4,10,11,8) has d10=4, d8=4 -> (4,3,4,3,3)!!
    //   N2=(2,3,8,9,5) has d8=4, d5=4 -> (4,3,4,3,3)!!
    //   N1=(1,2,5,6,7) has d5=4, and ONE of 6 or 7 is 4 (if d7=4, 7 is on B!! Wait: if B is (5,4,3,3,3) on (0,1), 7 IS on B -> d7=3, so d6=4!)
    inspect_structure("Gap 3: H14 (B on (0,1), d5=d8=d10=4, d6=4)", 14,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {2,5},{5,6},{6,7},{7,1},
         {3,8},{8,9},{9,5},
         {4,10},{10,11},{11,8},
         {0,12},{12,13},{13,10}},
        {4, 3, 3, 3, 3, 4, 4, 3, 4, 3, 4, 3, 3, 3});

    // What if in Gap 3 (B on (0,1)), N1=(1,2,5,6,7) is (4,3,4,3,3) with d6=4, and we DON'T absorb 6,7?!
    // Wait: if we ONLY take F + N4 + N3 + N2 (leaving N1 AND B unabsorbed):
    //   Then d5=4 has deg_H=2 -> ext=2 (Type-2) adj to 9 (Type-1) and 2 (Type-1)! Still T1-T2!
    // What if N4=(4,0,12,13,10) is (4,4,3,3,3) (d12=4, adj to 0), N3=(3,4,10,11,8) is (4,3,4,3,3) (d10=4?, no, d12=4 so d10=3):
    // Let's also check what happens if we absorb B too? No, B has d>=5.

    return 0;
}
