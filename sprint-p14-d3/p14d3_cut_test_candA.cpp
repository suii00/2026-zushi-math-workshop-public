// p14d3_cut_test_candA.cpp
// Test Candidate A (5-Band Edge-Split Type-2 Absorption: F1^- < H^- < E(G1) < H^+ < F1^+)
// with exact adversarial G1 verification on:
//   1. C1 + {a(0,10)} (closing C1's 2/143 failing partitions!)
//   2. R16b Embedding A + b(10) (sanity check + chords to b(10)?)
//   3. Placement 2b & Placement 2c-ii (explore subgraphs & Type-1--Type-2 adjacency)

#include <iostream>
#include <vector>
#include <algorithm>
#include <numeric>
#include <queue>
#include <random>
#include <functional>
#include <cstdint>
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

// Exact adversarial checker for ANY 5-band Type-2 Absorption labeling:
//   F1^- in [-1000, -500]
//   H^-  in [1, k-1]  (order[0..k-1])
//   E(G1) in [200, 300]
//   H^+  in [400 + k, 400 + m - 1] (order[k..m-1])
//   F1^+ in [1000, 1500]
// Vertices in V_2(H) ARE IN G_1! So a cycle can enter/leave G_1 at EITHER an outer node a_j (for block/singleton in W)
// OR at a Type-2 vertex v in V_2(H)!
// Any simple cycle C in G decomposes into G_1-segments (connecting any pair of distinct vertices in {outer nodes} U V_2(H))
// and (H U F_1)-segments.
// In G_1, ANY pair of distinct vertices x != y in ({outer nodes} U V_2(H)) can be connected by a G_1-path P_1:
//   - If BOTH entry & exit edges of P_1 are > 300 (HIGH), P_1 gives 1 guaranteed local min.
//   - Otherwise, P_1 gives 0 guaranteed local mins.
// Wait: for multi-segment cycles C = Q_1 P_1 Q_2 P_2 ..., if EVERY maximal (H U F_1)-segment Q (simple path between distinct
// vertices of V(G_1) = {outer nodes} U V_2(H), possibly passing through OTHER V(G_1) vertices ONLY via H U F_1!)
// satisfies:
//   mins_in_Q_against_[200,300] >= (both_ends_high ? 1 : 2),
// AND every simple cycle in H U F_1 has >= 2 local mins,
// then EVERY simple cycle in G (for EVERY outer graph G_1 and EVERY good phi_1!) has >= 2 local mins!
// Note: What if Q touches an internal V_2(H) vertex twice? A simple path Q cannot repeat vertices!
static bool check_candA_adversarial(
    int n, const vector<int>& type, const vector<pair<int,int>>& edges,
    const vector<int>& order, int k,
    const vector<int>& W, uint32_t W_minus, const vector<uint32_t>& blocks,
    const vector<int>& rankF, int& out_pen
) {
    int m = (int)edges.size();
    vector<int> h_val(m);
    for (int i = 0; i < m; ++i) {
        h_val[order[i]] = (i < k) ? (1 + i) : (400 + i);
    }
    uint32_t W_mask = 0; for (int w : W) W_mask |= (1u << w);

    vector<int> outer_of(n, -1);
    int nb = 0;
    for (uint32_t bm : blocks) {
        for (int v = 0; v < n; ++v) if ((bm >> v) & 1) outer_of[v] = n + nb;
        nb++;
    }
    for (int v = 0; v < n; ++v) if (((W_mask >> v) & 1) && outer_of[v] == -1) outer_of[v] = n + (nb++);

    int N_tot = n + nb;
    auto is_G1_node = [&](int u) { return (u >= n) || (type[u] == 2); };

    vector<vector<pair<int,int>>> adj(N_tot);
    for (int i = 0; i < m; ++i) {
        adj[edges[i].first].push_back({edges[i].second, h_val[i]});
        adj[edges[i].second].push_back({edges[i].first, h_val[i]});
    }
    for (int v = 0; v < n; ++v) {
        if (!((W_mask >> v) & 1)) continue;
        int val = ((W_minus >> v) & 1) ? (-1000 + rankF[v]) : (1000 + rankF[v]);
        adj[v].push_back({outer_of[v], val});
        adj[outer_of[v]].push_back({v, val});
    }

    out_pen = 0;
    vector<bool> vis(N_tot, false);
    vector<int> ev;

    auto check_cycle = [&](const vector<int>& e) {
        int L = (int)e.size(), mins = 0;
        for (int i = 0; i < L; ++i)
            if (e[i] < e[(i + L - 1) % L] && e[i] < e[(i + 1) % L]) mins++;
        if (mins < 2) out_pen += (2 - mins) * 10;
    };
    auto check_path = [&](const vector<int>& e) {
        int L = (int)e.size(), mins = 0;
        for (int i = 0; i < L; ++i) {
            bool lp = (i == 0) ? (e[0] < 200) : (e[i] < e[i-1]);
            bool ln = (i == L - 1) ? (e[L-1] < 200) : (e[i] < e[i+1]);
            if (lp && ln) mins++;
        }
        bool bh = (e[0] > 300 && e[L-1] > 300);
        int req = bh ? 1 : 2;
        if (mins < req) out_pen += (req - mins);
    };

    function<void(int, int, int)> dfs = [&](int start, int cur, int prev) {
        if (out_pen > 200) return;
        for (auto [nxt, val] : adj[cur]) {
            if (nxt == prev) continue;
            if (nxt == start && !ev.empty()) {
                if (start < cur) {
                    ev.push_back(val);
                    check_cycle(ev);
                    ev.pop_back();
                }
                continue;
            }
            if (vis[nxt]) continue;
            vis[nxt] = true;
            ev.push_back(val);
            if (is_G1_node(start) && is_G1_node(nxt) && nxt > start) {
                check_path(ev);
            }
            dfs(start, nxt, cur);
            ev.pop_back();
            vis[nxt] = false;
        }
    };
    for (int s = 0; s < N_tot; ++s) {
        vis[s] = true;
        dfs(s, s, -1);
        vis[s] = false;
    }
    return out_pen == 0;
}

static bool solve_candA_sa(
    int n, const vector<int>& type, const vector<pair<int,int>>& edges,
    const vector<int>& W, const vector<uint32_t>& blocks,
    uint64_t seed
) {
    int m = (int)edges.size();
    int nw = (int)W.size();
    mt19937_64 rng(seed);

    for (int r = 0; r < 50; ++r) {
        vector<int> order(m); iota(order.begin(), order.end(), 0);
        shuffle(order.begin(), order.end(), rng);
        int k = rng() % (m + 1);
        uint32_t Wm = 0;
        for (int w : W) if (rng() % 2) Wm |= (1u << w);
        vector<int> rankF(n, 0);
        for (int w : W) rankF[w] = rng() % 50;

        int ce = 0;
        check_candA_adversarial(n, type, edges, order, k, W, Wm, blocks, rankF, ce);
        if (ce == 0) return true;

        for (int step = 0; step < 3000; ++step) {
            int mv = rng() % 10;
            if (mv < 5) {
                int i = rng() % m, j = rng() % m;
                if (i == j) continue;
                swap(order[i], order[j]);
                int ne = 0; check_candA_adversarial(n, type, edges, order, k, W, Wm, blocks, rankF, ne);
                if (ne == 0) return true;
                if (ne <= ce || (rng() % 100) < 8) ce = ne;
                else swap(order[i], order[j]);
            } else if (mv < 7) {
                int nk = rng() % (m + 1);
                int ne = 0; check_candA_adversarial(n, type, edges, order, nk, W, Wm, blocks, rankF, ne);
                if (ne == 0) return true;
                if (ne <= ce || (rng() % 100) < 8) { ce = ne; k = nk; }
            } else if (mv < 9) {
                int w = W[rng() % nw];
                Wm ^= (1u << w);
                int ne = 0; check_candA_adversarial(n, type, edges, order, k, W, Wm, blocks, rankF, ne);
                if (ne == 0) return true;
                if (ne <= ce || (rng() % 100) < 8) ce = ne;
                else Wm ^= (1u << w);
            } else {
                int w = W[rng() % nw], old = rankF[w];
                rankF[w] = rng() % 50;
                int ne = 0; check_candA_adversarial(n, type, edges, order, k, W, Wm, blocks, rankF, ne);
                if (ne == 0) return true;
                if (ne <= ce || (rng() % 100) < 8) ce = ne;
                else rankF[w] = old;
            }
        }
    }
    return false;
}

int main() {
    // 1. Test C1 + {a(0,10)} on C1's failing blocks!
    cout << "=== 1. C1 + {a(0,10)} UNDER CANDIDATE A (5-BAND EDGE-SPLIT TYPE-2) ===\n";
    // C1 + a(11) adj {0, 10}:
    // 0: deg 4, edges 0-1, 0-4, 0-7, 0-11 -> Type-0!
    // 10: deg 3, edges 10-2, 10-9, 10-11 -> Type-0!
    // 3: deg 3, edges 3-2, 3-4, 3-8 -> Type-0!
    // 11(a): Type-2!
    // W = {1, 2, 4, 5, 6, 7, 8, 9} (all Type-1!)
    // Notice 11(a) is ONLY adjacent to 0(Type-0) and 10(Type-0)!
    {
        int n = 12;
        vector<int> type = {0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 2};
        vector<pair<int,int>> edges = {
            {0,1},{1,2},{2,3},{3,4},{4,0},
            {1,5},{5,6},{6,7},{7,0},
            {3,8},{8,9},{9,10},{10,2},
            {0,11},{10,11}
        };
        vector<int> W = {1, 2, 4, 5, 6, 7, 8, 9};
        vector<vector<uint32_t>> test_blks = {
            {(1u<<2)|(1u<<7)},
            {(1u<<2)|(1u<<7), (1u<<4)|(1u<<9)}
        };
        for (size_t i = 0; i < test_blks.size(); ++i) {
            bool ok = solve_candA_sa(n, type, edges, W, test_blks[i], 100 + i);
            cout << "  C1 + {a(0,10)} fail-case #" << i+1 << ": " << (ok ? "SAT (CANDIDATE A PASS)!" : "FAIL") << "\n";
        }
    }

    // 2. Test R16b as a pure 1-island (10v, 11e) under Candidate A (which is Edge-Split L3B + H^-/H^+!)
    cout << "\n=== 2. R16b (10v, 11e) PURE 1-ISLAND UNDER CANDIDATE A (NO b(10) NEEDED?) ===\n";
    {
        int n = 10;
        vector<int> type = {0, 1,1,1,1, 1,1,1,1,1};
        vector<pair<int,int>> edges = {
            {0,1},{1,2},{2,3},{3,4},{4,0},
            {0,5},{5,6},{6,7},{7,8},{8,9},{9,0}
        };
        vector<int> W = {1,2,3,4,5,6,7,8,9};
        // Test the classic Sea 2 / R16b crossing/non-crossing tricky block {4, 8}!
        bool ok1 = solve_candA_sa(n, type, edges, W, {(1u<<4)|(1u<<8)}, 201);
        cout << "  R16b base + {4, 8}: " << (ok1 ? "SAT!" : "FAIL") << "\n";
        bool ok2 = solve_candA_sa(n, type, edges, W, {(1u<<4)|(1u<<8), (1u<<1)|(1u<<5)}, 202);
        cout << "  R16b base + {4, 8}, {1, 5}: " << (ok2 ? "SAT!" : "FAIL") << "\n";
    }

    // 3. Test Placement 2b & Placement 2c-ii with Type-1--Type-2 adjacency under Candidate A!
    cout << "\n=== 3. PLACEMENT 2b / 2c-ii UNDER CANDIDATE A (EXPECT FAIL IF T1-T2 ADJ!) ===\n";
    {
        // Placement 2b minimal: F1=0-1-2-3-4-0 (deg0=4), F2=1-2-5-6-7-1 (deg5=4)
        // type: 0(t2), 1(t0), 2(t0), 3(t1), 4(t1), 5(t2), 6(t1), 7(t1)
        int n = 8;
        vector<int> type = {2, 0, 0, 1, 1, 2, 1, 1};
        vector<pair<int,int>> edges = {
            {0,1},{1,2},{2,3},{3,4},{4,0},
            {2,5},{5,6},{6,7},{7,1}
        };
        vector<int> W = {3, 4, 6, 7};
        bool ok = solve_candA_sa(n, type, edges, W, {}, 301);
        cout << "  Placement 2b (8v, Type-1--Type-2 adj): " << (ok ? "SAT!" : "FAIL (as predicted by No-Go)") << "\n";
    }

    return 0;
}
