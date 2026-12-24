// test_wave7_batch2.cpp
// Wave 7 Batch 2:
//   1. Four consecutive (6,3^4)-faces at a 6-vertex (14v, 17e) -> proves t1(v) <= 4 for 6-vtx!
//   2. Placement 2c-i + g1=(4,3,4,3,3) + g2=(4,3,4,3,3) (12v, 15e, ALL CHORDS!)
//   3. A2a: (4,4,4,3,3) + two (4,3^4) on (4,3)-edges + (4,4,3,3,3) on (0,1) (14v, 17e, ALL CHORDS!)
//   4. Crowded (4,4,3,4,3) + two (4,3^4) at 3-vtx + (4,4,3,3,3) on (4,4)-edge (13v, 16e, ALL CHORDS!)
//   5. (4,4,3,3,3) + two (4,3^4) on adj (4,3)-edge & (3,3)-edge (Placement 2c-i variant!) + (4,4,3,3,3) on (4,4)-edge?
//      (No, two adj (4,4,3,3,3) is ALREADY T4!)
//   6. (3^7)-7-face (7v, 7e) with L3 + L3B + L3C!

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

static bool sa_solve_l3(int n, const vector<pair<int,int>>& edges, const vector<uint32_t>& blocks,
                        vector<int>& out_order, uint64_t seed) {
    int m = (int)edges.size();
    mt19937_64 rng(seed);
    vector<int> perm(m);
    iota(perm.begin(), perm.end(), 0);
    auto eval = [&](const vector<int>& p) {
        uint32_t R[32];
        for (int i = 0; i < n; ++i) R[i] = 1u << i;
        int pen = 0;
        for (int e : p) {
            int a = edges[e].first, b = edges[e].second;
            for (int u = 0; u < n; ++u) if (((R[u] >> a) & 1) && ((R[u] >> b) & 1)) pen++;
            for (int u = 0; u < n; ++u) {
                if ((R[u] >> a) & 1) R[u] |= (1u << b);
                else if ((R[u] >> b) & 1) R[u] |= (1u << a);
            }
        }
        for (uint32_t bm : blocks)
            for (int u = 0; u < n; ++u) {
                int c = __builtin_popcount(R[u] & bm);
                if (c >= 2) pen += (c - 1) * 3;
            }
        return pen;
    };
    for (int r = 0; r < 25; ++r) {
        shuffle(perm.begin(), perm.end(), rng);
        int ce = eval(perm);
        if (ce == 0 && check_l3b_conditions(n, edges, perm, blocks, 0u, (1u << n) - 1)) { out_order = perm; return true; }
        for (int s = 0; s < 4000; ++s) {
            int i = rng() % m, j = rng() % m;
            if (i == j) continue;
            swap(perm[i], perm[j]);
            int ne = eval(perm);
            if (ne == 0 && check_l3b_conditions(n, edges, perm, blocks, 0u, (1u << n) - 1)) { out_order = perm; return true; }
            if (ne <= ce || (rng() % 100) < 5) ce = ne;
            else swap(perm[i], perm[j]);
        }
    }
    return false;
}

static vector<uint32_t> get_W_components(int n, const vector<pair<int,int>>& edges, const vector<int>& W) {
    uint32_t W_mask = 0;
    for (int w : W) W_mask |= (1u << w);
    vector<vector<int>> adj(n);
    for (auto [u, v] : edges)
        if (((W_mask >> u) & 1) && ((W_mask >> v) & 1)) { adj[u].push_back(v); adj[v].push_back(u); }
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

static bool sa_solve_l3b(int n, const vector<pair<int,int>>& edges, const vector<int>& W,
                         const vector<uint32_t>& blocks, vector<int>& out_order, uint32_t& out_Wm, uint64_t seed) {
    auto comps = get_W_components(n, edges, W);
    int nc = (int)comps.size();
    if (nc < 2 || nc > 12) return false;
    uint32_t W_all = 0;
    for (int w : W) W_all |= (1u << w);
    int m = (int)edges.size();
    mt19937_64 rng(seed);
    vector<int> perm(m);
    iota(perm.begin(), perm.end(), 0);
    for (int mask = 1; mask < (1 << nc) - 1; ++mask) {
        uint32_t Wm = 0;
        for (int i = 0; i < nc; ++i) if ((mask >> i) & 1) Wm |= comps[i];
        uint32_t Wp = W_all ^ Wm;
        bool splits = false;
        for (uint32_t bm : blocks) if ((bm & Wm) && (bm & Wp)) { splits = true; break; }
        if (!splits) continue;
        auto eval = [&](const vector<int>& p) {
            uint32_t R[32];
            for (int i = 0; i < n; ++i) R[i] = 1u << i;
            int pen = 0;
            for (int e : p) {
                int a = edges[e].first, b = edges[e].second;
                for (int u = 0; u < n; ++u) if (((R[u] >> a) & 1) && ((R[u] >> b) & 1)) pen++;
                for (int u = 0; u < n; ++u) {
                    if ((R[u] >> a) & 1) R[u] |= (1u << b);
                    else if ((R[u] >> b) & 1) R[u] |= (1u << a);
                }
            }
            for (int w = 0; w < n; ++w)
                if ((Wm >> w) & 1) pen += __builtin_popcount(R[w] & Wp) * 3;
            for (uint32_t bm : blocks) {
                uint32_t bm_m = bm & Wm, bm_p = bm & Wp;
                if (__builtin_popcount(bm_m) >= 2) {
                    for (int v = 0; v < n; ++v) {
                        int c = 0;
                        for (uint32_t t = bm_m; t; t &= t - 1) if ((R[__builtin_ctz(t)] >> v) & 1) c++;
                        if (c >= 2) pen += (c - 1) * 3;
                    }
                }
                if (__builtin_popcount(bm_p) >= 2) {
                    for (int u = 0; u < n; ++u) {
                        int c = __builtin_popcount(R[u] & bm_p);
                        if (c >= 2) pen += (c - 1) * 3;
                    }
                }
            }
            return pen;
        };
        for (int r = 0; r < 15; ++r) {
            shuffle(perm.begin(), perm.end(), rng);
            int ce = eval(perm);
            if (ce == 0 && check_l3b_conditions(n, edges, perm, blocks, Wm, Wp)) { out_order = perm; out_Wm = Wm; return true; }
            for (int s = 0; s < 3000; ++s) {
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
    uint32_t W_mask = 0;
    for (int w : W) W_mask |= (1u << w);
    int m = (int)edges.size();
    mt19937_64 rng(seed);
    vector<int> perm(m);
    iota(perm.begin(), perm.end(), 0);
    for (int r = 0; r < 40; ++r) {
        shuffle(perm.begin(), perm.end(), rng);
        auto eval = [&](const vector<int>& p) {
            uint32_t R[32];
            for (int i = 0; i < n; ++i) R[i] = 1u << i;
            int pen = 0;
            for (int e : p) {
                int a = edges[e].first, b = edges[e].second;
                for (int u = 0; u < n; ++u) if (((R[u] >> a) & 1) && ((R[u] >> b) & 1)) pen++;
                for (int u = 0; u < n; ++u) {
                    if ((R[u] >> a) & 1) R[u] |= (1u << b);
                    else if ((R[u] >> b) & 1) R[u] |= (1u << a);
                }
            }
            return pen;
        };
        int ce = eval(perm);
        for (int s = 0; s < 3000; ++s) {
            if (ce == 0) {
                for (int sp = 1; sp < m; ++sp)
                    if (check_l3c_split(n, edges, perm, sp, W_mask, blocks)) { out_order = perm; out_split = sp; return true; }
            }
            int i = rng() % m, j = rng() % m;
            if (i == j) continue;
            swap(perm[i], perm[j]);
            int ne = eval(perm);
            if (ne <= ce || (rng() % 100) < 15) ce = ne;
            else swap(perm[i], perm[j]);
        }
    }
    return false;
}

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

void test_1island_full(const string& name, int n, const vector<pair<int,int>>& base_edges,
                       const vector<int>& deg_G, const vector<int>& outer_order, bool include_chords = true) {
    auto t0 = chrono::steady_clock::now();
    cout << "==========================================================\n";
    cout << "Testing 1-island: " << name << " (n=" << n << ", m=" << base_edges.size() << ")\n";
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
            if (fail <= 3) {
                cout << "  [FAIL] ci=" << ci << " (+chords=" << chords_idx.size() << ") blocks:";
                for (uint32_t bm : p.blocks) {
                    cout << " {"; for (int v = 0; v < n; ++v) if ((bm >> v) & 1) cout << v << ","; cout << "}";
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
    // 1. Four consecutive (6,3^4)-faces at a 6-vertex (0) -> 14v, 17e!
    // Spokes from 0: 1, 2, 3, 4, 5.
    // F1: 0-1-6-7-2-0, F2: 0-2-8-9-3-0, F3: 0-3-10-11-4-0, F4: 0-4-12-13-5-0
    test_1island_full("B1-6v: Four consecutive (6,3^4)-faces at 6-vtx [base]", 14,
        {{0,1},{0,2},{0,3},{0,4},{0,5},
         {1,6},{6,7},{7,2},
         {2,8},{8,9},{9,3},
         {3,10},{10,11},{11,4},
         {4,12},{12,13},{13,5}},
        {6, 3,3,3,3,3, 3,3, 3,3, 3,3, 3,3},
        {0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 5}, false);

    // 2. Placement 2c-i + g1=(4,3,4,3,3) + g2=(4,3,4,3,3) (12v, 15e, ALL CHORDS!)
    // f = 0-1-2-3-4-0 (d(0)=4), g1 = 0-1-5-6-7-0 (d(0)=d(5)=4),
    // g2 = 1-2-8-9-5-1 (d(5)=d(8)=4), g3 = 2-3-10-11-8-2 (d(8)=4, rest 3 -> (4,3^4)!)
    // Check d_H: 0(3->1), 1(3->0), 2(3->0), 3(3->0), 4(2->1), 5(3->1), 6(2->1), 7(2->1), 8(3->1), 9(2->1), 10(2->1), 11(2->1).
    test_1island_full("R19: Placement 2c-i + two (4,3,4,3,3) g1,g2 [ALL CHORDS]", 12,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {1,5},{5,6},{6,7},{7,0},
         {2,8},{8,9},{9,5},
         {3,10},{10,11},{11,8}},
        {4, 3,3,3,3, 4, 3,3, 4, 3, 3,3},
        {0, 7, 6, 5, 9, 8, 11, 10, 4}, true);

    // 3. Crowded (4,4,3,4,3) + two (4,3^4) at 3-vtx 2 + (4,4,3,3,3) on (0,1) (13v, 16e, ALL CHORDS!)
    // F0 = 0-1-2-3-4-0 (d(0)=d(1)=d(3)=4, d(2)=d(4)=3)
    // F1 = 1-2-5-6-7-1 (d(1)=4, rest 3), F2 = 3-2-5-8-9-3 (d(3)=4, rest 3)
    // F3 = 0-1-10-11-12-0 (d(0)=d(1)=4, rest 3)
    // Check d_H: 0(3->1), 1(4->0), 2(3->0), 3(3->1), 4(2->1), 5(3->0), 6..12(2->1).
    test_1island_full("Crowded (4,4,3,4,3) + two (4,3^4) at 3-vtx + (4,4,3,3,3) on (0,1) [base]", 13,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {2,5},{5,6},{6,7},{7,1},
         {5,8},{8,9},{9,3},
         {1,10},{10,11},{11,12},{12,0}},
        {4, 4, 3, 4, 3, 3, 3,3, 3,3, 3,3,3},
        {0, 12, 11, 10, 7, 6, 8, 9, 3, 4}, false);

    // 4. (3^7)-7-face (7v, 7e, ALL CHORDS!)
    test_1island_full("(3^7)-7-face [ALL CHORDS]", 7,
        {{0,1},{1,2},{2,3},{3,4},{4,5},{5,6},{6,0}},
        {3,3,3,3,3,3,3},
        {0,1,2,3,4,5,6}, true);

    return 0;
}
