// p14d3_gap24_gap4.cpp
// Gap 4 Closer: Crowded Positive-Face / Relay Configurations (4a-4e)
// Tests ALL five configurations (and sub-configurations / neutral-neighbor completions)
// across ALL planar girth>=5 chord sets, ALL non-crossing partitions, AND
// automated homomorphic boundary-vertex identification safety checks,
// using L3 + L3B + L3C + Candidate A (5-Band Edge-Split Type-2 Absorption).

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

// --- Candidate A (5-Band Edge-Split Type-2 Absorption) ---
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

static bool solve_candA_sa(
    const CandAChecker& chk, const vector<int>& W, const vector<uint32_t>& blocks,
    vector<int>& out_ord, int& out_k, uint32_t& out_Wm, uint32_t& out_Wp, uint64_t seed
) {
    int m = (int)chk.edges.size(), nw = (int)W.size();
    mt19937_64 rng(seed);
    for (int r = 0; r < 50; ++r) {
        vector<int> ord(m); iota(ord.begin(), ord.end(), 0);
        shuffle(ord.begin(), ord.end(), rng);
        int k = rng() % (m + 1);
        uint32_t Wm = 0, Wp = 0;
        if (r == 0) { for (int w : W) Wp |= (1u << w); k = 0; }
        else if (r == 1) { for (int w : W) Wm |= (1u << w); k = m; }
        else { for (int w : W) { if (rng() % 2) Wm |= (1u << w); else Wp |= (1u << w); } }
        int ce = chk.penalty(ord, k, Wm, Wp, blocks);
        for (int s = 0; s < 3000; ++s) {
            if (ce == 0) { out_ord = ord; out_k = k; out_Wm = Wm; out_Wp = Wp; return true; }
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
                int ne = chk.penalty(ord, k, nWm, nWp, blocks);
                if (ne <= ce || (rng() % 100) < 8) { ce = ne; Wm = nWm; Wp = nWp; }
            }
        }
    }
    return false;
}

static int stress_test_candA(
    int n, const vector<int>& type, const vector<pair<int,int>>& edges,
    const vector<int>& order, int k,
    const vector<int>& W, uint32_t W_minus, uint32_t W_plus,
    const vector<uint32_t>& blocks, uint64_t seed, int trials = 200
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
    int N_tot = n + nb + 5;
    for (int j = 0; j < 5; ++j) g1_nodes.push_back(n + nb + j);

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
        if (!is_good_explicit(N_tot, fe, fl)) { cout << "  [BUG!!] CandA stress fail at " << t << "\n"; return passes; }
        passes++;
    }
    return passes;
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

static void test_config_full(const string& name, int n, const vector<pair<int,int>>& base_edges,
                             const vector<int>& deg_G, const vector<int>& outer_order, bool include_chords = true) {
    auto t0 = chrono::steady_clock::now();
    cout << "==========================================================\n";
    cout << "Testing: " << name << " (n=" << n << ", m=" << base_edges.size() << ")\n";
    vector<int> deg_H(n, 0);
    for (auto [u, v] : base_edges) { deg_H[u]++; deg_H[v]++; }
    vector<int> base_ext(n, 0);
    bool has_type2 = false;
    for (int v = 0; v < n; ++v) {
        base_ext[v] = deg_G[v] - deg_H[v];
        if (base_ext[v] < 0 || base_ext[v] > 2) {
            cout << "  ERROR: v=" << v << " ext_deg=" << base_ext[v] << "\n";
            return;
        }
        if (base_ext[v] == 2) has_type2 = true;
    }
    int homo_cnt = check_homomorphic_ids(n, base_edges, deg_G);
    cout << "  Homomorphic boundary-vertex ID pairs possible: " << homo_cnt << " | Type-2 vertices: " << (has_type2 ? "YES" : "NO") << "\n";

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

    int tot = 0, l3_ok = 0, l3b_ok = 0, l3c_ok = 0, candA_ok = 0, fail = 0;
    int adv_ok = 0, adv_tot = 0;
    for (size_t ci = 0; ci < chord_sets.size(); ++ci) {
        auto& [es, rem_ext, chords_idx] = chord_sets[ci];
        auto dist = all_pairs_dist(n, es);
        vector<int> type(n, 0), W, W_pos;
        for (int i = 0; i < (int)active_outer.size(); ++i) {
            int v = active_outer[i];
            if (rem_ext[v] == 1) { type[v] = 1; W.push_back(v); W_pos.push_back(i); }
            else if (rem_ext[v] == 2) { type[v] = 2; }
        }
        bool ci_has_t2 = false;
        for (int v = 0; v < n; ++v) if (type[v] == 2) ci_has_t2 = true;

        vector<Partition> parts;
        vector<vector<int>> bp;
        gen_nc_partitions(W, W_pos, chords_idx, dist, 0, bp, parts);

        CandAChecker chkA;
        bool chkA_init_ok = true;
        if (ci_has_t2) chkA_init_ok = chkA.init(n, type, es);

        vector<vector<int>> cache;
        for (const auto& p : parts) {
            tot++;
            if (!ci_has_t2) {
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
            } else {
                if (!chkA_init_ok) { fail++; continue; }
                vector<int> ord; int k = 0; uint32_t Wm = 0, Wp = 0;
                if (solve_candA_sa(chkA, W, p.blocks, ord, k, Wm, Wp, 7000 + tot)) {
                    candA_ok++;
                    if (tot <= 10 || (tot % 20 == 0)) {
                        adv_tot += 100;
                        adv_ok += stress_test_candA(n, type, es, ord, k, W, Wm, Wp, p.blocks, 9000 + tot, 100);
                    }
                    continue;
                }
                fail++;
            }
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
         << " | L3=" << l3_ok << " L3B=" << l3b_ok << " L3C=" << l3c_ok << " CandA=" << candA_ok << " FAIL=" << fail;
    if (adv_tot > 0) cout << " (AdvG1=" << adv_ok << "/" << adv_tot << ")";
    cout << " (" << sec << "s)\n";
    if (fail == 0) cout << "  >>> 100% ALL-CHORDS VERIFIED REDUCIBLE! <<<\n";
}

int main() {
    cout << "=== GAP 4: CROWDED POSITIVE-FACE / RELAY CONFIGURATIONS (4a-4e) ===\n";

    // 4a. C2: (4,4,4,3,3) + (4,4,3,3,3) on (0,1) + (4,3^4) on (4,0) + second (4,3^4) on (1,5)
    // Plus neighbor F4 on (1,2) = (4,4,3,3,3) or (4,4,3,3,3,3), OR neighbor F5 on (2,3) = (4,3^4)
    // F0=(0,1,2,3,4), F1=(0,1,5,6,7), F2=(4,0,8,9,10), F3=(1,5,11,12,13)
    // 4a-i: F4=(1,2,14,15,13) [(4,4,3,3,3) on (1,2) sharing (1,13) with F3, 16v, 20e]
    test_config_full("4a-i (C2 + F4(4,4,3,3,3) on (1,2) sharing (1,13))", 16,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {1,5},{5,6},{6,7},{7,0},
         {4,8},{8,9},{9,10},{10,0},
         {5,11},{11,12},{12,13},{13,1},
         {2,14},{14,15},{15,13}},
        {4, 4, 4, 3, 3, 3,3,3, 3,3,3, 3,3,3, 3,3},
        {10, 9, 8, 3, 2, 14, 15, 12, 11, 6, 7}, true);

    // 4a-ii: C2 + F4=(4,4,3,3,3,3) 6-face on (1,2) sharing (1,13) (17v, 21e)
    test_config_full("4a-ii (C2 + F4(4,4,3,3,3,3) 6-face on (1,2))", 17,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {1,5},{5,6},{6,7},{7,0},
         {4,8},{8,9},{9,10},{10,0},
         {5,11},{11,12},{12,13},{13,1},
         {2,14},{14,15},{15,16},{16,13}},
        {4, 4, 4, 3, 3, 3,3,3, 3,3,3, 3,3,3, 3,3,3},
        {10, 9, 8, 3, 2, 14, 15, 16, 12, 11, 6, 7}, true);

    // 4a-iii: C2 + F5=(4,3^4) on (2,3) (17v, 21e)
    test_config_full("4a-iii (C2 + F5(4,3^4) on (2,3))", 17,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {1,5},{5,6},{6,7},{7,0},
         {4,8},{8,9},{9,10},{10,0},
         {5,11},{11,12},{12,13},{13,1},
         {3,14},{14,15},{15,16},{16,2}},
        {4, 4, 4, 3, 3, 3,3,3, 3,3,3, 3,3,3, 3,3,3},
        {10, 9, 8, 14, 15, 16, 2, 13, 12, 11, 6, 7}, true);

    // 4b. (4,4,4,3,3) + two (4,3^4) on (2,3) and (4,0):
    // 4b-i: + (4,4,3,3,3) on (0,1) [= A2a, 14v, 17e]
    test_config_full("4b-i (A2a: (4,4,4,3,3) + two (4,3^4) on (2,3)&(4,0) + (4,4,3,3,3) on (0,1))", 14,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {3,5},{5,6},{6,7},{7,2},
         {0,8},{8,9},{9,10},{10,4},
         {1,11},{11,12},{12,13},{13,0}},
        {4, 4, 4, 3, 3, 3,3,3, 3,3,3, 3,3,3},
        {1, 2, 7, 6, 5, 10, 9, 8, 13, 12, 11}, true);

    // 4b-ii: + (4,4,3,3,3,3) 6-face on (0,1) (15v, 18e)
    test_config_full("4b-ii ((4,4,4,3,3) + two (4,3^4) on (2,3)&(4,0) + (4,4,3,3,3,3) on (0,1))", 15,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {3,5},{5,6},{6,7},{7,2},
         {0,8},{8,9},{9,10},{10,4},
         {1,11},{11,12},{12,13},{13,14},{14,0}},
        {4, 4, 4, 3, 3, 3,3,3, 3,3,3, 3,3,3,3},
        {1, 2, 7, 6, 5, 10, 9, 8, 14, 13, 12, 11}, true);

    // 4c. (4,4,3,4,3) + (4,4,3,3,3) on (0,1) + (4,3^4) on (1,2) + second (4,3^4) on (0,7):
    // F0=(0,1,2,3,4), F1=(0,1,5,6,7), F2=(1,2,8,9,10), F3=(0,7,11,12,13)
    // 4c-i: + F4=(4,3^4) on (2,3) sharing (2,8) (16v, 20e)
    test_config_full("4c-i (4c + F4(4,3^4) on (2,3))", 16,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {1,5},{5,6},{6,7},{7,0},
         {2,8},{8,9},{9,10},{10,1},
         {7,11},{11,12},{12,13},{13,0},
         {3,14},{14,15},{15,8}},
        {4, 4, 3, 4, 3, 3,3,3, 3,3,3, 3,3,3, 3,3},
        {13, 12, 11, 6, 5, 10, 9, 15, 14, 3, 4}, true);

    // 4c-ii: + F5=(4,3^4) on (3,4) (17v, 21e)
    test_config_full("4c-ii (4c + F5(4,3^4) on (3,4))", 17,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {1,5},{5,6},{6,7},{7,0},
         {2,8},{8,9},{9,10},{10,1},
         {7,11},{11,12},{12,13},{13,0},
         {4,14},{14,15},{15,16},{16,3}},
        {4, 4, 3, 4, 3, 3,3,3, 3,3,3, 3,3,3, 3,3,3},
        {13, 12, 11, 6, 5, 10, 9, 8, 3, 16, 15, 14}, true);

    // 4c-iii: + F6=(4,3,4,3,3) on (4,0) sharing (0,13) & F5=(4,3,4,3,3) on (3,4) sharing (4,14) (18v, 23e)
    // F6=(0,4,14,15,13) [d(14)=4, d(15)=3], F5=(3,4,14,16,17) [d(16)=d(17)=3]
    test_config_full("4c-iii (4c + F6(4,3,4,3,3) on (4,0) + F5(4,3,4,3,3) on (3,4))", 18,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {1,5},{5,6},{6,7},{7,0},
         {2,8},{8,9},{9,10},{10,1},
         {7,11},{11,12},{12,13},{13,0},
         {4,14},{14,15},{15,13},
         {3,17},{17,16},{16,14}},
        {4, 4, 3, 4, 3, 3,3,3, 3,3,3, 3,3,3, 4,3, 3,3},
        {3, 17, 16, 14, 15, 12, 11, 6, 5, 10, 9, 8}, true);

    // 4d. (4,4,3,4,3) + two (4,3^4) on non-adjacent edges:
    // 4d-i: (1,2) and (4,0) [v3 has ext=2, neighbors 2 and 4 both Type-0! Direct Candidate A!]
    test_config_full("4d-i ((4,4,3,4,3) + two (4,3^4) on (1,2)&(4,0)) [CandA]", 11,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {2,5},{5,6},{6,7},{7,1},
         {4,8},{8,9},{9,10},{10,0}},
        {4, 4, 3, 4, 3, 3,3,3, 3,3,3},
        {0, 1, 7, 6, 5, 3, 8, 9, 10}, true);

    // 4d-ii: (2,3) and (4,0) + (4,4,3,3,3) on (0,1) (14v, 17e)
    test_config_full("4d-ii ((4,4,3,4,3) + two (4,3^4) on (2,3)&(4,0) + (4,4,3,3,3) on (0,1))", 14,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {3,5},{5,6},{6,7},{7,2},
         {0,8},{8,9},{9,10},{10,4},
         {1,11},{11,12},{12,13},{13,0}},
        {4, 4, 3, 4, 3, 3,3,3, 3,3,3, 3,3,3},
        {1, 11, 12, 13, 8, 9, 10, 3, 5, 6, 7}, true);

    // 4d-ii-6: (2,3) and (4,0) + (4,4,3,3,3,3) 6-face on (0,1) (15v, 18e)
    test_config_full("4d-ii-6 ((4,4,3,4,3) + two (4,3^4) on (2,3)&(4,0) + (4,4,3,3,3,3) on (0,1))", 15,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {3,5},{5,6},{6,7},{7,2},
         {0,8},{8,9},{9,10},{10,4},
         {1,11},{11,12},{12,13},{13,14},{14,0}},
        {4, 4, 3, 4, 3, 3,3,3, 3,3,3, 3,3,3,3},
        {1, 11, 12, 13, 14, 8, 9, 10, 3, 5, 6, 7}, true);

    // 4e. (4,4,4,4,3) + two (4,3^4) on (3,4),(4,0) + (4,4,3,3,3) relay:
    // Note: F1=(3,4,7,6,5) and F2=(4,0,9,8,7) share edge (4,7)!
    // 4e-sub1: relay F3=(1,2,10,11,12) on (1,2) (13v, 16e, 1-island even BEFORE F4!)
    test_config_full("4e-sub1 ((4,4,4,4,3) + two (4,3^4) on (3,4)&(4,0) + (4,4,3,3,3) relay on (1,2))", 13,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {4,7},{7,6},{6,5},{5,3},
         {0,9},{9,8},{8,7},
         {1,12},{12,11},{11,10},{10,2}},
        {4, 4, 4, 4, 3, 3,3,3, 3,3, 3,3,3},
        {0, 9, 8, 6, 5, 3, 2, 10, 11, 12, 1}, true);

    // 4e-relay01-a: relay F3=(0,1,10,11,12) on (0,1) + F6=(4,4,3,3,3) on (2,3) [F6=(2,3,15,14,13)] (16v, 20e, 1-island!)
    // (Covers relay on (0,1) AND by symmetry relay on (2,3) when opposite (4,4)-edge is neutral 5-face!)
    test_config_full("4e-relay01-a ((4,4,4,4,3) + two (4,3^4) + F3(0,1) + F6(2,3) 5-face)", 16,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {4,7},{7,6},{6,5},{5,3},
         {0,9},{9,8},{8,7},
         {1,10},{10,11},{11,12},{12,0},
         {2,13},{13,14},{14,15},{15,3}},
        {4, 4, 4, 4, 3, 3,3,3, 3,3, 3,3,3, 3,3,3},
        {1, 10, 11, 12, 9, 8, 6, 5, 15, 14, 13, 2}, true);

    // 4e-relay01-b: relay F3=(0,1,10,11,12) on (0,1) + F6=(4,4,3,3,3,3) 6-face on (2,3) [F6=(2,3,16,15,14,13)] (17v, 21e)
    test_config_full("4e-relay01-b ((4,4,4,4,3) + two (4,3^4) + F3(0,1) + F6(2,3) 6-face)", 17,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {4,7},{7,6},{6,5},{5,3},
         {0,9},{9,8},{8,7},
         {1,10},{10,11},{11,12},{12,0},
         {2,13},{13,14},{14,15},{15,16},{16,3}},
        {4, 4, 4, 4, 3, 3,3,3, 3,3, 3,3,3, 3,3,3,3},
        {1, 10, 11, 12, 9, 8, 6, 5, 16, 15, 14, 13, 2}, true);

    // 4e-relay01-c: relay F3=(0,1,10,11,12) on (0,1) + F4=(4,3^4) on (1,10) + F5=(4,4,3,3,3) on (1,2) (18v, 24e)
    test_config_full("4e-relay01-c ((4,4,4,4,3) + two (4,3^4) + F3(0,1) + F4(1,10) + F5(1,2))", 18,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {4,7},{7,6},{6,5},{5,3},
         {0,9},{9,8},{8,7},
         {1,10},{10,11},{11,12},{12,0},
         {10,13},{13,14},{14,15},{15,1},
         {2,16},{16,17},{17,15}},
        {4, 4, 4, 4, 3, 3,3,3, 3,3, 3,3,3, 3,3,3, 3,3},
        {12, 11, 13, 14, 17, 16, 2, 3, 5, 6, 8, 9}, true);

    return 0;
}
