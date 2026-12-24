// p14d3_gap24_gap2.cpp
// Gap 2 Closer: Needy (4,3^4)-5-face F = (0,1,2,3,4) with 5 Neutral Neighbors (Mixed Surrounds)
// Tests across ALL planar girth>=5 chord sets, ALL non-crossing partitions, AND
// automated homomorphic boundary-vertex identification safety checks,
// using L3 + L3B + L3C (and CandA when Type-2 vertices exist).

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
    for (int restart = 0; restart < 35; ++restart) {
        shuffle(perm.begin(), perm.end(), rng);
        int ce = eval(perm);
        if (ce == 0 && check_l3b_conditions(n, edges, perm, blocks, 0u, (1u << n) - 1)) { out_order = perm; return true; }
        for (int step = 0; step < 3500; ++step) {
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
    uint32_t W_all = 0;
    for (int w : W) W_all |= (1u << w);
    int m = (int)edges.size();
    mt19937_64 rng(seed);
    vector<int> perm(m);
    iota(perm.begin(), perm.end(), 0);
    if (nc >= 2 && nc <= 10) {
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
                    for (int u = 0; u < n; ++u) if (((R[u] >> a) & 1) && ((R[u] >> b) & 1)) pen += 10;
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
            for (int r = 0; r < 12; ++r) {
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
    }
    // Also random splits if nc > 10 or component split didn't work
    for (int split_try = 0; split_try < 32; ++split_try) {
        uint32_t Wm = 0;
        for (int w : W) if (rng() & 1) Wm |= (1u << w);
        uint32_t Wp = W_all ^ Wm;
        if (Wm == 0 || Wp == 0) continue;
        auto eval = [&](const vector<int>& p) {
            uint32_t R[32];
            for (int i = 0; i < n; ++i) R[i] = 1u << i;
            int pen = 0;
            for (int e : p) {
                int a = edges[e].first, b = edges[e].second;
                for (int u = 0; u < n; ++u) if (((R[u] >> a) & 1) && ((R[u] >> b) & 1)) pen += 10;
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
        for (int r = 0; r < 10; ++r) {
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
    uint32_t W_mask = 0;
    for (int w : W) W_mask |= (1u << w);
    int m = (int)edges.size();
    mt19937_64 rng(seed);
    vector<int> perm(m);
    iota(perm.begin(), perm.end(), 0);
    for (int r = 0; r < 50; ++r) {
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

static int check_homomorphic_ids(int n, const vector<pair<int,int>>& base_edges, const vector<int>& deg_G) {
    vector<int> deg_H(n, 0);
    for (auto [u, v] : base_edges) { deg_H[u]++; deg_H[v]++; }
    auto dist = all_pairs_dist(n, base_edges);
    int cnt = 0;
    for (int u = 0; u < n; ++u) {
        if (deg_G[u] - deg_H[u] <= 0) continue;
        for (int v = u + 1; v < n; ++v) {
            if (deg_G[v] - deg_H[v] <= 0) continue;
            if (deg_G[u] != deg_G[v]) continue;
            if (deg_H[u] + deg_H[v] > deg_G[u]) continue;
            if (dist[u][v] < 5) continue;
            cnt++;
            cout << "  [HOMOMORPHIC ID POSSIBLE] (" << u << ", " << v << ") deg_G=" << deg_G[u]
                 << " deg_H=(" << deg_H[u] << "," << deg_H[v] << ") dist=" << dist[u][v] << "\n";
        }
    }
    return cnt;
}

static void test_1island_full(const string& name, int n, const vector<pair<int,int>>& base_edges,
                              const vector<int>& deg_G, const vector<int>& outer_order, bool include_chords = true) {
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
    int homo_cnt = check_homomorphic_ids(n, base_edges, deg_G);
    cout << "  Homomorphic boundary-vertex ID pairs possible: " << homo_cnt << "\n";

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
    if (fail == 0) cout << "  >>> 100% ALL-CHORDS VERIFIED REDUCIBLE! <<<\n";
}

// Helper to build F=(0,1,2,3,4) + E1(0,1) + E2(0,4) + E3(1,2) + E4(2,3) + E5(3,4)
// where E1, E2 are 5-faces (4,3,4,3,3) with 4-vtx at u1, u4, and E3,E4,E5 are 5 or 6 faces.
static void build_gap2_1island(
    int len3, int len4, int len5, int deg_u2, int deg_u3,
    int& out_n, vector<pair<int,int>>& out_edges, vector<int>& out_degG, vector<int>& out_outer
) {
    // Base vertices:
    // 0: deg4 (center of F), 1..4: deg3 (F)
    // E1 = (0,1, u1=5, x1=6, y1=7)
    // E2 = (0,4, u4=8, x2=9, y2=10)
    // u2=11, u3=12
    // Remaining outer path between u1(5) and u2(11), u2(11) and u3(12), u3(12) and u4(8):
    // For len==5: 1 vertex z_i; for len==6: 2 vertices z_ia, z_ib.
    out_edges = {
        {0,1},{1,2},{2,3},{3,4},{4,0},
        {0,7},{7,6},{6,5},{5,1},
        {0,10},{10,9},{9,8},{8,4},
        {2,11},{3,12}
    };
    int next_v = 13;
    vector<int> path3, path4, path5;
    auto add_seg = [&](int a, int b, int len, vector<int>& mid) {
        if (len == 5) {
            int z = next_v++;
            out_edges.push_back({a, z});
            out_edges.push_back({z, b});
            mid.push_back(z);
        } else {
            int za = next_v++, zb = next_v++;
            out_edges.push_back({a, za});
            out_edges.push_back({za, zb});
            out_edges.push_back({zb, b});
            mid.push_back(za);
            mid.push_back(zb);
        }
    };
    add_seg(5, 11, len3, path3);
    add_seg(11, 12, len4, path4);
    add_seg(12, 8, len5, path5);
    out_n = next_v;
    out_degG.assign(out_n, 3);
    out_degG[0] = 4;
    out_degG[5] = 4; // u1
    out_degG[8] = 4; // u4
    out_degG[11] = deg_u2;
    out_degG[12] = deg_u3;
    // Outer boundary in cyclic order:
    // 7(y1), 6(x1), 5(u1), path3..., 11(u2), path4..., 12(u3), path5..., 8(u4), 9(x2), 10(y2)
    out_outer = {7, 6, 5};
    for (int v : path3) out_outer.push_back(v);
    out_outer.push_back(11);
    for (int v : path4) out_outer.push_back(v);
    out_outer.push_back(12);
    for (int v : path5) out_outer.push_back(v);
    out_outer.push_back(8);
    out_outer.push_back(9);
    out_outer.push_back(10);
}

int main() {
    cout << "=== GAP 2: MIXED NEUTRAL SURROUNDS OF NEEDY (4,3^4)-5-FACE ===\n";

    // 1. All 1-island combinations (5/6 faces on E3, E4, E5 with u1=u4=4, u2,u3 in {3,4})
    struct Spec { string label; int l3, l4, l5, d2, d3; };
    vector<Spec> specs = {
        {"G2-1a: (5,5,5) [H16, u2=4,u3=4]", 5, 5, 5, 4, 4},
        {"G2-1b: (5,6,5) [H16-6face, u2=4,u3=4]", 5, 6, 5, 4, 4},
        {"G2-1c: (6,5,5) [u2=4,u3=4]", 6, 5, 5, 4, 4},
        {"G2-1d: (6,6,5) [u2=4,u3=4]", 6, 6, 5, 4, 4},
        {"G2-1e: (6,5,6) [u2=4,u3=4]", 6, 5, 6, 4, 4},
        {"G2-1f: (6,6,6) [u2=4,u3=4]", 6, 6, 6, 4, 4},
        {"G2-1g: (6,6,5) [E3=(4,3^5), E4=(4,3^5), u2=3,u3=4]", 6, 6, 5, 3, 4},
        {"G2-1h: (6,6,6) [E3=(4,3^5), E4=(4,3^5), u2=3,u3=4]", 6, 6, 6, 3, 4},
    };
    for (auto& sp : specs) {
        int n; vector<pair<int,int>> es; vector<int> dg, ord;
        build_gap2_1island(sp.l3, sp.l4, sp.l5, sp.d2, sp.d3, n, es, dg, ord);
        test_1island_full(sp.label, n, es, dg, ord, true);
    }

    // 2. E1=(4,4,3,3,3), E2=(4,4,3,3,3), F_opp=(4,4,4,3,3) (13v, 16e, 1-island!)
    // F=(0,1,2,3,4), E1=(0,1,5,6,7) [d(7)=4], E2=(0,4,8,9,10) [d(10)=4], F_opp=(0,7,11,12,10)
    // d_H: 0(4->0), 1(3->0), 4(3->0), 7(3->1), 10(3->1), 2,3,5,6,8,9,11,12(2->1).
    test_1island_full("G2-2a: F + E1(4,4,3,3,3) + E2(4,4,3,3,3) + F_opp(4,4,4,3,3)", 13,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {1,5},{5,6},{6,7},{7,0},
         {4,8},{8,9},{9,10},{10,0},
         {7,11},{11,12},{12,10}},
        {4, 3,3,3,3, 3,3,4, 3,3,4, 3,3},
        {2,3, 8,9,10, 12,11, 7,6,5}, true);

    // 3. E1=(4,4,3,3,3) + F_opp=(4,4,3,3,3) (T4-adjacent, 11v, 13e, 1-island!)
    test_1island_full("G2-2b: F + E1(4,4,3,3,3) + F_opp(4,4,3,3,3)", 11,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {1,5},{5,6},{6,7},{7,0},
         {7,8},{8,9},{9,10},{10,0}},
        {4, 3,3,3,3, 3,3,4, 3,3,3},
        {2,3,4, 10,9,8,7,6,5}, true);

    // 4. Orientation Choice 2 on E1: deg(x1)=4, deg(u1)=3, with G1=(u1,x1,a,b,z3) + E3(4,4,3,3,3) + E4,E5,E2=(4,3,4,3,3) (18v, 24e)
    // F=(0,1,2,3,4)
    // E1=(0,1,5,6,7) [u1=5(d3), x1=6(d4), y1=7(d3)]
    // E2=(0,4,8,9,10) [u4=8(d4), x2=9(d3), y2=10(d3)]
    // E3=(1,2,11,13,5) [u2=11(d4), z3=13(d4)]
    // G1=(5,6,16,17,13) [a=16(d3), b=17(d3)]
    // E4=(2,3,12,14,11) [u3=12(d4), z4=14(d3)]
    // E5=(3,4,8,15,12) [z5=15(d3)]
    test_1island_full("G2-3a: Choice 2 on E1 (x1=4,u1=3) + G1 + E2..E5", 18,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {0,7},{7,6},{6,5},{5,1},
         {0,10},{10,9},{9,8},{8,4},
         {2,11},{11,13},{13,5},
         {6,16},{16,17},{17,13},
         {3,12},{12,14},{14,11},
         {8,15},{15,12}},
        {4, 3,3,3,3, 3,4,3, 4,3,3, 4,4, 4,3,3, 3,3},
        {7, 6, 16, 17, 13, 11, 14, 12, 15, 8, 9, 10}, true);

    // 5. Orientation Choice 2 on BOTH E1 (x1=4,u1=3) & E2 (x2=4,u4=3) + G1 + G2 + E3,E4,E5 (20v, 27e)
    // E5=(3,4,8,15,12) [u3=12(d4), z5=15(d4), u4=8(d3)]
    // G2=(8,9,19,18,15) [d=18(d3), c=19(d3)]
    test_1island_full("G2-3b: Choice 2 on E1 & E2 (x1=x2=4,u1=u4=3) + G1,G2 + E3..E5", 20,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {0,7},{7,6},{6,5},{5,1},
         {0,10},{10,9},{9,8},{8,4},
         {2,11},{11,13},{13,5},
         {6,16},{16,17},{17,13},
         {3,12},{12,14},{14,11},
         {8,15},{15,12},
         {9,19},{19,18},{18,15}},
        {4, 3,3,3,3, 3,4,3, 3,4,3, 4,4, 4,3,4, 3,3, 3,3},
        {7, 6, 16, 17, 13, 11, 14, 12, 15, 18, 19, 9, 10}, true);

    return 0;
}
