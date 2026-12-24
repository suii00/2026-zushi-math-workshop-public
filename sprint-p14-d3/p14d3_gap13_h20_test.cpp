// p14d3_gap13_h20_test.cpp
// Test the exact topologically-valid 20-vertex, 25-edge pure 1-island H_20
// (properly keeping 4 spokes at every deg-4 vertex!) for:
//   - Gap 1b (d0=4, d5=4)
//   - Gap 1c (d0=4, d6=4)
//   - Gap 1d (d4=4, d6=4)
//   - Gap 3 (B on (2,3), N1,N4=(4,3,4,3,3), N2,N3=(4,3^5)-6-faces, proper 4 spokes at 0!)
// under L3 / L3B / L3C (base + ALL chords for Gap 3 and sample/full chords for H_20).

#include <iostream>
#include <vector>
#include <string>
#include <algorithm>
#include <numeric>
#include <queue>
#include <random>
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
    for (int r = 0; r < 25; ++r) {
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
        for (int r = 0; r < 10; ++r) {
            shuffle(perm.begin(), perm.end(), rng);
            int ce = eval(perm);
            if (ce == 0 && check_l3b_conditions(n, edges, perm, blocks, Wm, Wp)) { out_order = perm; out_Wm = Wm; return true; }
            for (int s = 0; s < 2000; ++s) {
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
                              const vector<int>& deg_G, const vector<int>& outer_order, bool include_chords = true) {
    auto t0 = chrono::steady_clock::now();
    vector<int> deg_H(n, 0);
    for (auto [u, v] : base_edges) { deg_H[u]++; deg_H[v]++; }
    vector<int> base_ext(n, 0);
    for (int v = 0; v < n; ++v) {
        base_ext[v] = deg_G[v] - deg_H[v];
        if (base_ext[v] < 0 || base_ext[v] > 1) {
            cout << "[SKIP] " << name << ": v=" << v << " ext=" << base_ext[v] << "\n";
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

    int tot = 0, l3_ok = 0, l3b_ok = 0, fail = 0;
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
            fail++;
        }
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "[1-island] " << name << ": Chords=" << chord_sets.size() << " Total=" << tot
         << " | L3=" << l3_ok << " L3B=" << l3b_ok << " FAIL=" << fail
         << " (" << sec << "s)\n";
}

int main() {
    // 1. 1b H_20 (d0=4, d5=4):
    //    F1=(0,1,2,3,4), F2=(1,2,5,6,7)
    //    FL=(0,1,7,8,9), F67=(6,7,8,10,11), F56=(5,6,11,12,13) [13=b]
    //    FR=(3,2,5,14,15), F34=(4,3,15,16,17), F04=(0,4,17,18,19) [19=a]
    //    Spokes at 0: 1,4,9,19 (deg_H=4, ext=0). Spokes at 5: 2,6,13,14 (deg_H=4, ext=0).
    //    4-vtx corners: 8, 11, 15, 17 (all deg_H=3, ext=1).
    //    Outer cycle: 9,8,10,11,12,13, 14,15,16,17,18,19 (12 vertices!).
    test_1island_full("1b: H_20 (proper 4 spokes at 0,5) [base]", 20,
        {{0,1},{1,2},{2,3},{3,4},{4,0},{2,5},{5,6},{6,7},{7,1},
         {7,8},{8,9},{9,0},
         {8,10},{10,11},{11,6},
         {11,12},{12,13},{13,5},
         {5,14},{14,15},{15,3},
         {15,16},{16,17},{17,4},
         {17,18},{18,19},{19,0}},
        {4, 3,3,3,3, 4, 3,3, 4,3, 3,4, 3,3, 3,4, 3,4, 3,3},
        {9,8,10,11,12,13, 14,15,16,17,18,19}, false);

    // 2. 1c H_20 (d0=4, d6=4):
    //    0 has spokes 1,4,9,19. 6 has spokes 5,7,11(u),12(v) (so F67=(6,7,8,10,11), F56=(5,6,12,13,14)).
    //    Wait: FL=(0,1,7,8,9)[d8=4], F67=(6,7,8,10,11)[d6=4,d8=4,d10=d11=3],
    //    F56=(5,6,12,13,14)[d6=4,d14=4], FR=(3,2,5,14,15)[d14=4,d15=4],
    //    F34=(4,3,15,16,17)[d15=4,d17=4], F04=(0,4,17,18,19)[d0=4,d17=4]!
    test_1island_full("1c: H_20 (proper 4 spokes at 0,6) [base]", 20,
        {{0,1},{1,2},{2,3},{3,4},{4,0},{2,5},{5,6},{6,7},{7,1},
         {7,8},{8,9},{9,0},
         {8,10},{10,11},{11,6},
         {6,12},{12,13},{13,14},{14,5},
         {14,15},{15,3},
         {15,16},{16,17},{17,4},
         {17,18},{18,19},{19,0}},
        {4, 3,3,3,3, 3, 4,3, 4,3, 3,3, 3,3,4, 4, 3,4, 3,3},
        {9,8,10,11, 12,13,14,15,16,17,18,19}, false);

    // 3. 1d H_20 (d4=4, d6=4):
    //    4 has spokes 0,3,17,18. 6 has spokes 5,7,11,12.
    //    FL=(0,1,7,8,9)[d8=4,d9=4], F67=(6,7,8,10,11)[d6=4,d8=4],
    //    F56=(5,6,12,13,14)[d6=4,d14=4], FR=(3,2,5,14,15)[d14=4,d15=4],
    //    F34=(4,3,15,16,17)[d4=4,d15=4], F04=(0,4,18,19,9)[d4=4,d9=4]!
    test_1island_full("1d: H_20 (proper 4 spokes at 4,6) [base]", 20,
        {{0,1},{1,2},{2,3},{3,4},{4,0},{2,5},{5,6},{6,7},{7,1},
         {7,8},{8,9},{9,0},
         {8,10},{10,11},{11,6},
         {6,12},{12,13},{13,14},{14,5},
         {14,15},{15,3},
         {15,16},{16,17},{17,4},
         {4,18},{18,19},{19,9}},
        {3, 3,3,3,4, 3, 4,3, 4,4, 3,3, 3,3,4, 4, 3,3, 3,3},
        {9,8,10,11, 12,13,14,15,16,17, 18,19}, false);

    // 4. Gap 3 corrected (0 has 4 spokes 1,4,7,14; N1=(0,1,5,6,7), N4=(4,0,14,15,11),
    //    N2=(1,2,8,9,10,5)[6-face], N3=(3,4,11,12,13,16)[6-face]):
    test_1island_full("Gap 3 (B on (2,3), proper 4 spokes at 0, N2,N3=(4,3^5)-6-faces) [base]", 17,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {1,5},{5,6},{6,7},{7,0},
         {2,8},{8,9},{9,10},{10,5},
         {4,11},{11,15},{15,14},{14,0},
         {11,12},{12,13},{13,16},{16,3}},
        {4, 3,3,3,3, 4, 3,3, 3,3,3, 4, 3,3, 3,3,3},
        {7,6,5,10,9,8, 16,13,12,11,15,14}, false);

    return 0;
}
