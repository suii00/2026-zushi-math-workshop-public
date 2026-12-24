// p14d3_gap13_extra.cpp
// Check remaining clean combinations & G1-modification stress tests:
//   1. 1a-homo (8=11) with d10=4? (Type-2 at 10 -> check CandA!)
//   2. 1d with FL=(4,3^5)-6-face or FR=(4,3^5)-6-face
//   3. Gap 3 with 4 neutral 6-faces (B on (0,1), (1,2), (2,3))
//   4. Adversarial stress test of 6-band + E_rep on 1a (F1+F2+FL), 1b (F1 U F2), Gap 3 B on (2,3), Gap 3 B on (0,1)!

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

static bool sa_solve_l3(int n, const vector<pair<int,int>>& edges, const vector<uint32_t>& blocks,
                        vector<int>& out_order, uint64_t seed) {
    int m = (int)edges.size();
    vector<int> perm(m); iota(perm.begin(), perm.end(), 0);
    mt19937_64 rng(seed);
    auto eval = [&](const vector<int>& ord) {
        uint32_t R[32]; for (int i = 0; i < n; ++i) R[i] = (1u << i);
        int err = 0;
        for (int e : ord) {
            int a = edges[e].first, b = edges[e].second;
            for (int u = 0; u < n; ++u) if (((R[u] >> a) & 1) && ((R[u] >> b) & 1)) err += 10;
            for (int u = 0; u < n; ++u) {
                if ((R[u] >> a) & 1) R[u] |= (1u << b);
                else if ((R[u] >> b) & 1) R[u] |= (1u << a);
            }
        }
        for (uint32_t bm : blocks) for (int u = 0; u < n; ++u) {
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
            int i = rng() % m, j = rng() % m; if (i == j) continue;
            swap(perm[i], perm[j]);
            int ne = eval(perm);
            if (ne == 0) { out_order = perm; return true; }
            if (ne <= ce || (rng() % 100) < 5) ce = ne; else swap(perm[i], perm[j]);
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
        for (const auto& blk : blocks_pos) if (blk.size() >= 2) {
            uint32_t mask = 0; for (int pos : blk) mask |= (1u << W[pos]);
            p.blocks.push_back(mask);
        }
        out.push_back(p); return;
    }
    int v = W[idx], v_opos = W_outer_pos[idx];
    blocks_pos.push_back({idx});
    gen_nc_partitions(W, W_outer_pos, chords_idx, dist, idx + 1, blocks_pos, out);
    blocks_pos.pop_back();
    for (int b = 0; b < (int)blocks_pos.size(); ++b) {
        bool dist_ok = true; for (int pos : blocks_pos[b]) if (dist[W[pos]][v] < 3) { dist_ok = false; break; }
        if (!dist_ok) continue;
        int last_b = blocks_pos[b].back(), u_opos = W_outer_pos[last_b];
        bool cc = false;
        for (auto [ca, cb] : chords_idx) if ((ca < u_opos && u_opos < cb) != (ca < v_opos && v_opos < cb)) { cc = true; break; }
        if (cc) continue;
        bool cr = false;
        for (int c = 0; c < (int)blocks_pos.size(); ++c) {
            if (c == b) continue;
            bool hb = false, ha = false;
            for (int pos : blocks_pos[c]) { if (pos < last_b) hb = true; else if (pos > last_b) ha = true; }
            if (hb && ha) { cr = true; break; }
        }
        if (cr) continue;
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
        int u = outer_order[i]; if (cur_ext_deg[u] <= 0) continue;
        for (int j = i + 1; j < k; ++j) {
            int v = outer_order[j]; if (cur_ext_deg[v] <= 0) continue;
            if (dist[u][v] < 4) continue;
            bool crosses = false;
            for (auto [a, b] : cur_chords_idx)
                if ((a < i && i < b && b < j) || (i < a && a < j && j < b)) { crosses = true; break; }
            if (crosses) continue;
            cur_chords_idx.push_back({i, j}); cur_ext_deg[u]--; cur_ext_deg[v]--; cur_edges.push_back({u, v});
            gen_chord_sets(n, outer_order, i, cur_chords_idx, cur_ext_deg, cur_edges, results);
            cur_edges.pop_back(); cur_ext_deg[u]++; cur_ext_deg[v]++; cur_chords_idx.pop_back();
        }
    }
}

static void test_l3_allchords(const string& name, int n, const vector<pair<int,int>>& base_edges,
                              const vector<int>& deg_G, const vector<int>& outer_order) {
    vector<int> deg_H(n, 0); for (auto [u, v] : base_edges) { deg_H[u]++; deg_H[v]++; }
    vector<int> base_ext(n, 0); for (int v = 0; v < n; ++v) base_ext[v] = deg_G[v] - deg_H[v];
    vector<int> active_outer; for (int v : outer_order) if (base_ext[v] > 0) active_outer.push_back(v);
    vector<tuple<vector<pair<int,int>>, vector<int>, vector<pair<int,int>>>> chord_sets;
    vector<pair<int,int>> cc; vector<int> ce = base_ext; vector<pair<int,int>> ces = base_edges;
    gen_chord_sets(n, active_outer, 0, cc, ce, ces, chord_sets);
    int tot = 0, sat = 0, fail = 0;
    for (size_t ci = 0; ci < chord_sets.size(); ++ci) {
        auto& [es, rem_ext, chords_idx] = chord_sets[ci];
        auto dist = all_pairs_dist(n, es);
        vector<int> W, W_pos;
        for (int i = 0; i < (int)active_outer.size(); ++i)
            if (rem_ext[active_outer[i]] > 0) { W.push_back(active_outer[i]); W_pos.push_back(i); }
        vector<Partition> parts; vector<vector<int>> bp;
        gen_nc_partitions(W, W_pos, chords_idx, dist, 0, bp, parts);
        for (const auto& p : parts) {
            tot++; vector<int> sol;
            if (sa_solve_l3(n, es, p.blocks, sol, 100 + tot)) sat++; else fail++;
        }
    }
    cout << "[L3 ALL-CHORDS] " << name << ": Chords=" << chord_sets.size()
         << " Total=" << tot << " L3=" << sat << " FAIL=" << fail << "\n";
}

static void solve_and_stress_6band_rep(
    const string& name, int n, const vector<int>& type, const vector<pair<int,int>>& edges,
    const vector<int>& W, const vector<pair<int,int>>& rep_pairs, uint64_t seed
) {
    int m = (int)edges.size(), nb = (int)W.size(), N_tot = n + nb;
    vector<int> outer_of(n, -1); for (int i = 0; i < nb; ++i) outer_of[W[i]] = n + i;
    auto is_G1_node = [&](int u) { return (u >= n) || (type[u] == 2); };
    vector<vector<bool>> in_rep(N_tot, vector<bool>(N_tot, false));
    for (auto [w, v2] : rep_pairs) in_rep[outer_of[w]][v2] = in_rep[v2][outer_of[w]] = true;

    auto eval = [&](const vector<int>& order, int k1, int k2, uint32_t Wm, const vector<int>& rankF) {
        vector<int> h_val(m);
        for (int i = 0; i < m; ++i) h_val[order[i]] = (i < k1) ? (100 + i) : ((i < k2) ? (400 + i) : (800 + i));
        vector<vector<pair<int,int>>> adj(N_tot);
        for (int i = 0; i < m; ++i) { adj[edges[i].first].push_back({edges[i].second, h_val[i]}); adj[edges[i].second].push_back({edges[i].first, h_val[i]}); }
        for (int w : W) {
            int val = ((Wm >> w) & 1) ? (1 + rankF[w]) : (600 + rankF[w]);
            adj[w].push_back({outer_of[w], val}); adj[outer_of[w]].push_back({w, val});
        }
        int pen = 0; vector<bool> vis(N_tot, false); vector<int> ev;
        function<void(int, int, int)> dfs = [&](int start, int cur, int prev) {
            if (pen > 100) return;
            for (auto [nxt, val] : adj[cur]) {
                if (nxt == prev) continue;
                if (nxt == start && !ev.empty()) {
                    if (start < cur) {
                        ev.push_back(val); int L = (int)ev.size(), mins = 0;
                        for (int i = 0; i < L; ++i) if (ev[i] < ev[(i+L-1)%L] && ev[i] < ev[(i+1)%L]) mins++;
                        if (mins < 2) pen += (2 - mins) * 10; ev.pop_back();
                    }
                    continue;
                }
                if (vis[nxt]) continue; vis[nxt] = true; ev.push_back(val);
                if (is_G1_node(start) && is_G1_node(nxt) && nxt > start) {
                    int L = (int)ev.size(), mins = 0;
                    for (int i = 0; i < L; ++i) {
                        bool lp = (i == 0) ? (ev[0] < 200) : (ev[i] < ev[i-1]);
                        bool ln = (i == L-1) ? (ev[L-1] < 200) : (ev[i] < ev[i+1]);
                        if (lp && ln) mins++;
                    }
                    bool xh = (ev[0] > 300), yh = (ev[L-1] > 300);
                    int g1_min = in_rep[start][nxt] ? ((xh || yh) ? 1 : 0) : ((xh && yh) ? 1 : 0);
                    if (mins + g1_min < 2) pen += (2 - mins - g1_min);
                }
                dfs(start, nxt, cur); ev.pop_back(); vis[nxt] = false;
            }
        };
        for (int s = 0; s < N_tot; ++s) { vis[s] = true; dfs(s, s, -1); vis[s] = false; }
        return pen;
    };

    mt19937_64 rng(seed);
    for (int r = 0; r < 60; ++r) {
        vector<int> ord(m); iota(ord.begin(), ord.end(), 0); shuffle(ord.begin(), ord.end(), rng);
        int k1 = rng() % (m + 1), k2 = k1 + (rng() % (m - k1 + 1));
        uint32_t Wm = 0; for (int w : W) if (rng() % 2) Wm |= (1u << w);
        vector<int> rf(n, 0); for (int w : W) rf[w] = rng() % 10;
        int ce = eval(ord, k1, k2, Wm, rf);
        for (int s = 0; s < 3000; ++s) {
            if (ce == 0) {
                // Stress-test 500 random G1 + E_rep graphs!
                vector<int> rank(m); for (int i = 0; i < m; ++i) rank[ord[i]] = i;
                vector<int> g1_nodes;
                for (int v = 0; v < n; ++v) if (type[v] == 2) g1_nodes.push_back(v);
                for (int j = 0; j < nb; ++j) g1_nodes.push_back(n + j);
                int NN = n + nb + 6;
                for (int j = 0; j < 6; ++j) g1_nodes.push_back(n + nb + j);
                int pass = 0;
                for (int tr = 0; tr < 500; ++tr) {
                    vector<pair<int,int>> g1p;
                    for (size_t i = 0; i < g1_nodes.size(); ++i)
                        for (size_t j = i + 1; j < g1_nodes.size(); ++j)
                            g1p.push_back({g1_nodes[i], g1_nodes[j]});
                    shuffle(g1p.begin(), g1p.end(), rng);
                    uint64_t R[64]; for (int i = 0; i < NN; ++i) R[i] = (1ULL << i);
                    for (auto [w, v2] : rep_pairs) {
                        int u = outer_of[w], v = v2;
                        bool ok = true; for (int x = 0; x < NN; ++x) if (((R[x]>>u)&1) && ((R[x]>>v)&1)) { ok = false; break; }
                        if (ok) for (int x = 0; x < NN; ++x) { if ((R[x]>>u)&1) R[x]|=(1ULL<<v); else if ((R[x]>>v)&1) R[x]|=(1ULL<<u); }
                    }
                    vector<pair<int,int>> fe; vector<int> fl; int lbl = 250;
                    for (auto [u, v] : g1p) {
                        if ((rng() % 100) < 35) continue;
                        bool ok = true; for (int x = 0; x < NN; ++x) if (((R[x]>>u)&1) && ((R[x]>>v)&1)) { ok = false; break; }
                        if (ok) {
                            fe.push_back({u, v}); fl.push_back(lbl++);
                            for (int x = 0; x < NN; ++x) { if ((R[x]>>u)&1) R[x]|=(1ULL<<v); else if ((R[x]>>v)&1) R[x]|=(1ULL<<u); }
                        }
                    }
                    for (int i = 0; i < m; ++i) {
                        fe.push_back(edges[i]);
                        int rnk = rank[i];
                        fl.push_back((rnk < k1) ? (100 + rnk) : ((rnk < k2) ? (400 + rnk) : (800 + rnk)));
                    }
                    for (int w : W) {
                        fe.push_back({w, outer_of[w]});
                        fl.push_back(((Wm >> w) & 1) ? (1 + rf[w]) : (600 + rf[w]));
                    }
                    if (!is_good_explicit(NN, fe, fl)) { cout << name << ": BUG at tr=" << tr << "\n"; return; }
                    pass++;
                }
                cout << "[6-BAND + E_rep] " << name << ": SAT! (k1=" << k1 << " k2=" << k2 << ", G1+E_rep stress=" << pass << "/500 PASS)\n";
                return;
            }
            int mv = rng() % 10;
            if (mv < 5) {
                int i = rng() % m, j = rng() % m; if (i == j) continue; swap(ord[i], ord[j]);
                int ne = eval(ord, k1, k2, Wm, rf);
                if (ne <= ce || (rng() % 100) < 8) ce = ne; else swap(ord[i], ord[j]);
            } else if (mv < 8) {
                int nk1 = rng() % (m + 1), nk2 = nk1 + (rng() % (m - nk1 + 1));
                int ne = eval(ord, nk1, nk2, Wm, rf);
                if (ne <= ce || (rng() % 100) < 8) { ce = ne; k1 = nk1; k2 = nk2; }
            } else {
                int w = W[rng() % W.size()]; Wm ^= (1u << w);
                int ne = eval(ord, k1, k2, Wm, rf);
                if (ne <= ce || (rng() % 100) < 8) ce = ne; else Wm ^= (1u << w);
            }
        }
    }
    cout << "[6-BAND + E_rep] " << name << ": FAIL\n";
}

int main() {
    // 1. Gap 3 with 4 neutral 6-faces around F=(0,1,2,3,4) [d0=4]:
    //    Wait: 4 neutral (4,3^5)-6-faces? Let's test B on (0,1), N1..N4 = (4,3^5)-6-faces!
    //    Wait: N1=(1,2,5,6,7,8)[d5=4], N2=(2,3,9,10,11,5)[d5=4], N3=(3,4,12,13,14,9)[d9=4], N4=(4,0,15,16,17,12)[d0=4,d12=4 -> (4,4,3,3,3,3)!]
    //    Even simpler: N1,N2=(4,3^5), N3,N4=(4,3^5) -> check if clean 1-island passes L3 all chords!
    test_l3_allchords("Gap 3 (B on (0,1), N1,N2,N3=(4,3^5)-6-faces, N4=(4,4,3^4)-6-face)", 18,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {2,5},{5,6},{6,7},{7,8},{8,1},
         {3,9},{9,10},{10,11},{11,5},
         {4,12},{12,13},{13,14},{14,9},
         {0,15},{15,16},{16,17},{17,12}},
        {4, 3,3,3,3, 4, 3,3,3, 4, 3,3, 4, 3,3, 3,3,3},
        {0, 15,16,17,12,13,14,9,10,11,5,6,7,8});

    // 2. Adversarial stress test of 6-band + E_rep on all 4 SAT cases:
    solve_and_stress_6band_rep("1b (F1 U F2, rep={4-0,3-0,6-5,7-5})", 8, {2, 0,0, 1,1, 2, 1,1},
        {{0,1},{1,2},{2,3},{3,4},{4,0},{2,5},{5,6},{6,7},{7,1}},
        {3, 4, 6, 7}, {{4,0},{3,0},{6,5},{7,5}}, 111);
    solve_and_stress_6band_rep("1a (F1+F2+FL, rep={7-8,9-8,6-8,0-8})", 10, {1, 0,0, 1,1,1,1,1, 2, 1},
        {{0,1},{1,2},{2,3},{3,4},{4,0},{2,5},{5,6},{6,7},{7,1},{7,8},{8,9},{9,0}},
        {0, 4, 3, 5, 6, 7, 9}, {{7,8},{9,8},{6,8},{0,8}}, 112);
    solve_and_stress_6band_rep("Gap 3 B on (2,3) (rep={9-8,5-8,11-12,10-12})", 15,
        {0, 0,0,0,0, 1,1,1, 2,1, 1,1,2, 1,1},
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {1,5},{5,6},{6,7},{7,0},
         {2,8},{8,9},{9,5},
         {4,10},{10,11},{11,12},{12,3},
         {10,13},{13,14},{14,0}},
        {5,6,7,9,10,11,13,14}, {{9,8},{5,8},{11,12},{10,12}}, 113);
    solve_and_stress_6band_rep("Gap 3 B on (0,1) (rep={5-6,7-6,9-6,12-6})", 14,
        {1, 0,0,0,0, 1,2,1, 1,1, 1,1, 1,1},
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {2,5},{5,6},{6,7},{7,1},
         {3,8},{8,9},{9,5},
         {4,10},{10,11},{11,8},
         {0,12},{12,13},{13,10}},
        {0,5,7,8,9,10,11,12,13}, {{5,6},{7,6},{9,6},{12,6}}, 114);

    return 0;
}
