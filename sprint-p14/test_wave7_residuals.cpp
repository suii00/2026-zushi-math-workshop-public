// test_wave7_residuals.cpp
// Wave 7: Test Edge-Split Lemma 3B, Lemma 3C, and Type-2 Absorption on the 3 residual sub-gaps
// for delta(G) >= 3 planar girth >= 5 graphs:
//   1. Config A: (4,4,4,3,3) + two (4,4,3,3,3) on its two (4,4)-edges (L3B / L3C)
//   2. Crowded (4,4,4,3,3): (4,4,4,3,3) + two (4,3^4) on (2,3) & (4,0) + (4,4,3,3,3) on (0,1)
//   3. Placement 2b of (3,3)-adj (4,3^4) + F_L=(4,3,4,3,3) + F_R=(4,3,4,3,3) (pure 1-island!)
//   4. Placement 2c-i & 2c-ii of (3,3)-adj (4,3^4) + F_L + F_R (Type-2 Absorption!)
//   5. Crowded (4,3,4,3,3,3)-6-face + two (4,3^4) on (4,3)-edges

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
                        vector<int>& out_order, uint64_t seed, int restarts = 25, int steps = 4000) {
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
    for (int r = 0; r < restarts; ++r) {
        shuffle(perm.begin(), perm.end(), rng);
        int ce = eval(perm);
        if (ce == 0 && check_l3b_conditions(n, edges, perm, blocks, 0u, (1u << n) - 1)) { out_order = perm; return true; }
        for (int s = 0; s < steps; ++s) {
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
        // Quick check: does Wm actually split some block?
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
                for (int sp = 1; sp < m; ++sp) {
                    if (check_l3c_split(n, edges, perm, sp, W_mask, blocks)) {
                        out_order = perm; out_split = sp; return true;
                    }
                }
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

// --- Partition & Chord generators for 1-islands ---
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
            if (sa_solve_l3(n, es, p.blocks, sol, 100 + tot)) {
                cache.push_back(sol);
                l3_ok++;
                continue;
            }
            // Try L3B
            uint32_t Wm = 0;
            if (sa_solve_l3b(n, es, W, p.blocks, sol, Wm, 2000 + tot)) {
                l3b_ok++;
                continue;
            }
            // Try L3C
            int sp = 0;
            if (sa_solve_l3c(n, es, W, p.blocks, sol, sp, 5000 + tot)) {
                l3c_ok++;
                continue;
            }
            fail++;
            if (fail <= 5) {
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

// --- Type-2 Absorption (Unified BFT11 + Lemma 3) ---
struct SimplePath { int u, v, kind; vector<int> eidx; };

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
            int e = ord[r];
            int a = edges[e].first, b = edges[e].second;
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

void test_typed_base(const string& name, int n, const vector<int>& type,
                     const vector<pair<int,int>>& edges, const vector<int>& W_order) {
    auto t0 = chrono::steady_clock::now();
    cout << "==========================================================\n";
    cout << "Testing Type-2 Absorption (base, no chords): " << name << " (n=" << n << ", m=" << edges.size() << ")\n";
    vector<SimplePath> paths;
    vector<vector<vector<vector<int>>>> pair_paths;
    bool dist_violated = false;
    collect_paths(n, type, edges, paths, pair_paths, dist_violated);
    if (dist_violated) { cout << "  DIST VIOLATED!\n"; return; }
    cout << "  Simple paths: " << paths.size() << "\n";
    auto dist = all_pairs_dist(n, edges);
    vector<int> W_pos(W_order.size());
    iota(W_pos.begin(), W_pos.end(), 0);
    vector<Partition> parts;
    vector<vector<int>> bp;
    gen_nc_partitions(W_order, W_pos, {}, dist, 0, bp, parts);

    int tot = 0, sat = 0, fail = 0;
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
        for (const auto& sol : cache) if (verify_typed(n, edges, paths, block_paths, sol, out_k)) { ok = true; break; }
        if (!ok) {
            vector<int> sol;
            if (solve_typed_sa(n, edges, paths, block_paths, sol, out_k, 1000 + tot)) { ok = true; cache.push_back(sol); }
        }
        if (ok) sat++;
        else {
            fail++;
            if (fail <= 3) {
                cout << "  [FAIL] blocks:";
                for (uint32_t bm : p.blocks) {
                    cout << " {"; for (int v = 0; v < n; ++v) if ((bm >> v) & 1) cout << v << ","; cout << "}";
                }
                cout << "\n";
            }
        }
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "  Total=" << tot << " SAT=" << sat << " FAIL=" << fail << " (" << sec << "s)\n";
    if (fail == 0) cout << "  >>> 100% SAT (base, no chords)! <<<\n";
}

int main() {
    // 1. Config A: (4,4,4,3,3) + two (4,4,3,3,3) on its two (4,4)-edges (11v, 13e) — ALL CHORD SETS!
    test_1island_full("Config A: (4,4,4,3,3) + two (4,4,3,3,3) on its two (4,4)-edges", 11,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {1,5},{5,6},{6,7},{7,0},
         {1,8},{8,9},{9,10},{10,2}},
        {4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3},
        {0, 7, 6, 5, 8, 9, 10, 2, 3, 4}, true);

    // 2. Crowded (4,4,4,3,3): F0=(0,1,2,3,4) [d=4 at 0,1,2] + F1=(4,3^4) on (2,3) + F2=(4,3^4) on (4,0) + F3=(4,4,3,3,3) on (0,1)
    // Wait: F0=0-1-2-3-4-0, F1=2-3-5-6-7-2, F2=4-0-8-9-10-4, F3=0-1-11-12-13-0
    // d_H(0)=4(t0), d_H(1)=3(t1), d_H(2)=3(t1), d_H(3)=3(t0), d_H(4)=3(t0), rest=2(t1).
    // Outer order: 1, 2, 7, 6, 5, 10, 9, 8, 13, 12, 11
    test_1island_full("A2a: (4,4,4,3,3) + two (4,3^4) on (4,3)-edges + (4,4,3,3,3) on (0,1) [base]", 14,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {3,5},{5,6},{6,7},{7,2},
         {0,8},{8,9},{9,10},{10,4},
         {1,11},{11,12},{12,13},{13,0}},
        {4, 4, 4, 3, 3, 3,3,3, 3,3,3, 3,3,3},
        {1, 2, 7, 6, 5, 10, 9, 8, 13, 12, 11}, false);

    // 3. Placement 2b of (3,3)-adj (4,3^4) + F_L=(4,3,4,3,3) + F_R=(4,3,4,3,3) (12v, 15e, PURE 1-ISLAND!)
    // F1=0-1-2-3-4-0 (d(0)=4), F2=1-2-5-6-7-1 (d(5)=4).
    // F_L on 0-1-7: 0-1-7-8-9-0 (d(8)=4, d(9)=3 -> (4,3,3,4,3), OR d(9)=4, d(8)=3 -> (4,3,3,3,4) = (4,4,3,3,3)!)
    // Wait: if F_L=(4,3,4,3,3) on 0-1-7, since d(1)=d(7)=3 and d(0)=4, the 2nd 4-vertex of F_L MUST be 8 (adj to 7, non-adj to 0)!
    // Wait: then d_H(8)=2, d_G(8)=4 -> ext(8)=2 (TYPE 2)! NOT a 1-island!
    // Let's check: 8 is adj to 7 (d_H(7)=3 -> TYPE 0!) and 9 (d_H(9)=2 -> TYPE 1!) -> 8 adj to 9 (type 1)!
    // What if F_L is (4,3^4)?? No, R7 forbids (4,3^4) adj (4,3^4) on (4,3)-edge!
    // What if F_L is (4,3,4,3,3) with 4-vtx at 8, and we check Type-2? Wait: 8 is adj to 9 (type 1) so dist=1!
    // What if F_L is (4,3,4,3,3,3)? No!
    // WAIT: In Placement 2b, F1=(0,1,2,3,4) [d(0)=4], F2=(1,2,5,6,7) [d(5)=4]:
    // Notice that F_L = (0,1,7,8,9) has 4-vtx at 0 and 8, so 8 has ext=2; F_R = (3,2,5,10,11) has 4-vtx at 5 and 11, so 11 has ext=2.
    // What if INSTEAD we test Placement 2b + F_L=(4,3,3,3,3)? Impossible by R7!
    // Wait: what if we test Placement 2c-ii: F1=(0,1,2,3,4) [d(4)=4], F2=(1,2,5,6,7) [d(6)=4],
    // + F_L=(0,1,7,8,9) [d(8)=d(9)=3 -> WAIT: (3^5) forbidden! So one of 8,9 is deg 4 -> ext=2!]
    // Let's test Placement 2c-ii with F_L=(0,1,7,8,9) where d(8)=d(9)=3 JUST TO SEE if 4,6 Type-2 works, AND
    // let's test Placement 2b with F_L=(0,1,7,8,9) where 8,9 are 3-vertices? No, F_L would be (4,3^4) (forbidden by R7!).
    // Wait: if F_L is (4,3,4,3,3), then 8 is deg 4, so F_L is NOT (4,3^4)!
    // Let's check Placement 2a + (4,3,4,3,3,3)-6-face F_L (11v, 13e, PURE 1-ISLAND! Test with L3B + L3C!):
    test_1island_full("Placement 2a + (4,3,4,3,3,3)-6-face F_L (11v, 13e) [base]", 11,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {2,5},{5,6},{6,7},{7,1},
         {7,8},{8,9},{9,10},{10,0}},
        {4, 3,3, 3,3, 3,3, 4, 3,3,3},
        {0, 10, 9, 8, 7, 6, 5, 3, 4}, false);

    // 4. Crowded (4,3,4,3,3,3)-6-face: F0=(0,1,2,3,4,5) [d(0)=d(2)=4] + F1=(4,3^4) on (0,5) + F2=(4,3^4) on (2,3)
    // F0: 0-1-2-3-4-5-0, F1: 0-5-6-7-8-0, F2: 2-3-9-10-11-2
    // Check d_H: 0(3->1), 1(2->1), 2(3->1), 3(3->0), 4(2->1), 5(3->0), 6..11(2->1). PURE 1-ISLAND!!
    test_1island_full("Crowded (4,3,4,3,3,3)-6-face + two (4,3^4) on (0,5) & (2,3) [base]", 12,
        {{0,1},{1,2},{2,3},{3,4},{4,5},{5,0},
         {5,6},{6,7},{7,8},{8,0},
         {3,9},{9,10},{10,11},{11,2}},
        {4, 3, 4, 3, 3, 3, 3,3,3, 3,3,3},
        {0, 1, 2, 11, 10, 9, 4, 6, 7, 8}, false);

    // 5. Crowded (4,3,4,3,3,3)-6-face + two (4,3^4) on (0,1) & (2,1) meeting at 3-vtx 1!
    // F0: 0-1-2-3-4-5-0, F1: 0-1-6-7-8-0, F2: 2-1-6-9-10-2
    // d_H: 0(3->1), 1(3->0), 2(3->1), 3(2->1), 4(2->1), 5(2->1), 6(3->0), 7,8,9,10(2->1). PURE 1-ISLAND!!
    test_1island_full("Crowded (4,3,4,3,3,3)-6-face + two (4,3^4) on (0,1) & (2,1) [ALL CHORDS]", 11,
        {{0,1},{1,2},{2,3},{3,4},{4,5},{5,0},
         {1,6},{6,7},{7,8},{8,0},
         {6,9},{9,10},{10,2}},
        {4, 3, 4, 3, 3, 3, 3, 3,3, 3,3},
        {0, 8, 7, 9, 10, 2, 3, 4, 5}, true);

    // 6. Crowded (4,4,3,3,3,3)-6-face + two (4,3^4) on (0,5) & (1,2)!
    // F0: 0-1-2-3-4-5-0 (d(0)=d(1)=4), F1: 0-5-6-7-8-0, F2: 1-2-9-10-11-1. PURE 1-ISLAND!!
    test_1island_full("Crowded (4,4,3,3,3,3)-6-face + two (4,3^4) on (0,5) & (1,2) [base]", 12,
        {{0,1},{1,2},{2,3},{3,4},{4,5},{5,0},
         {5,6},{6,7},{7,8},{8,0},
         {2,9},{9,10},{10,11},{11,1}},
        {4, 4, 3, 3, 3, 3, 3,3,3, 3,3,3},
        {0, 1, 11, 10, 9, 3, 4, 6, 7, 8}, false);

    // 7. Crowded (4,3,3,4,3,3)-6-face + two (4,3^4) on (0,5) & (3,4)!
    // F0: 0-1-2-3-4-5-0 (d(0)=d(3)=4), F1: 0-5-6-7-8-0, F2: 3-4-9-10-11-3. PURE 1-ISLAND!!
    test_1island_full("Crowded (4,3,3,4,3,3)-6-face + two (4,3^4) on (0,5) & (3,4) [base]", 12,
        {{0,1},{1,2},{2,3},{3,4},{4,5},{5,0},
         {5,6},{6,7},{7,8},{8,0},
         {4,9},{9,10},{10,11},{11,3}},
        {4, 3, 3, 4, 3, 3, 3,3,3, 3,3,3},
        {0, 1, 2, 3, 11, 10, 9, 6, 7, 8}, false);

    // 8. (4,3^4) + (4,4,3,3,3) + (4,4,4,3,3)?? Wait: let's also test (4,3^4) + (4,3,4,3,3) + (4,4,3,3,3) etc.
    // First let's test Placement 2c-ii with Type-2 at 4,6 (just to verify Type-2 behavior on 12v):
    // Wait: 8,9,10,11 are type 1, 0,1,2,3,5,7 are type 0, 4,6 are type 2!
    test_typed_base("Placement 2c-ii (4,6 type-2, 8,9,10,11 type-1)", 12,
        {0, 0, 0, 0, 2, 0, 2, 0, 1, 1, 1, 1},
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {2,5},{5,6},{6,7},{7,1},
         {7,8},{8,9},{9,0},
         {5,10},{10,11},{11,3}},
        {9, 8, 10, 11});

    return 0;
}
