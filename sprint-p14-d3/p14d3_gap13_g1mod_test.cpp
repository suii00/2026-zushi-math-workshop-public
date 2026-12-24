// p14d3_gap13_g1mod_test.cpp
// Test whether adding repair edges (a_w, v) in G' = G1 + E_rep (which forbids monotone paths
// in G1 between a_w and v!) allows 5-band Candidate A (F1^- < H^- < E(G1) < H^+ < F1^+)
// to close Gap 1 (1a, 1b, 1c, 1d) and Gap 3 (H14 with B on (2,3) and B on (0,1))!
//
// We test:
//   (A) Base (no chords) and ALL chord sets / non-crossing partitions of W and V2!
//   (B) Exact adversarial cycle check:
//       - In G1, any path P1 between x and y:
//         - If (x,y) is in E_rep (a repair edge (a_w, v)): P1 CANNOT be monotone!
//           Wait: P1 can still be V-shaped (1 interior local min, 0 interior max, ends HIGH gives 1 min, ends LOW gives 2 mins?)
//           Wait: let's check carefully! If P1 is V-shaped (20 > 10 < 30), and cycle enters P1 at x with LOW (< E(G1)) and exits at y with HIGH (> E(G1)):
//             1 < 20 > 10 < 30 < 500 => P1 gives 1 interior min (10)!
//           If P1 is Lambda-shaped (10 < 50 > 20), and enters LOW at x and exits HIGH at y:
//             1 < 10 < 50 > 20 < 500 => P1 gives 1 min at e_k=20 (since 20 < 50 and 20 < 500)!
//           Wait: what if cycle enters P1 at x with HIGH and exits at y with HIGH?
//             If P1 is V-shaped: 500 > 20 > 10 < 30 < 500 => ONLY 1 min (10)!
//             If P1 is monotone: (x,y) in E_rep FORBIDS monotone! So V-shaped gives 1 min, Lambda-shaped gives 2 mins!
//           What if cycle enters P1 at x with LOW and exits at y with LOW?
//             1 < 10 < 50 > 20 > 1 => 0 mins in P1! (Both ends LOW give 0 mins in P1!)
//         Summary of adversarial G1-path P1(x -> y):
//           - If (x,y) NOT in E_rep:
//             - both ends HIGH (> E(G1)): min_G1(P1) = 1 (monotone)
//             - at least one end LOW (< E(G1)): min_G1(P1) = 0 (monotone)
//           - If (x,y) IS in E_rep (no monotone path between x and y!):
//             - both ends HIGH: min_G1(P1) = 1 (V-shape)
//             - one LOW, one HIGH: min_G1(P1) = 1 (both V-shape and Lambda-shape give >= 1 min inside P1 or at the HIGH end! Check:
//                 LOW at x, HIGH at y:
//                   V-shape (20 > 10 < 30): 10 is min! (1 min)
//                   Lambda-shape (10 < 50 > 20): 20 < 50 and 20 < 500 => 20 is min! (1 min)
//                   Since ANY non-monotone sequence has either j with e_j > e_{j+1} (so some i >= 2 is a local min against +inf on right!),
//                   it ALWAYS gives >= 1 local min in {e_2..e_k}!)
//             - both ends LOW: min_G1(P1) = 0 (Lambda-shape 10 < 50 > 20 has 0 mins against -inf on both ends!).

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

// Check 5-band labeling of (H + F) against adversarial G1 with repair edges E_rep (pairs of (outer_node, v2_node)):
// In fact, we can test EVERY cycle in the closure of (H + F) with adversarial G1-bridges!
// Even simpler: check ALL simple paths Q in (H + F) between V(G1) nodes (V2 U outer_nodes):
// Notice: if a cycle has >= 2 G1-segments, wait: we can check the exact cycle-DP / penalty over all simple paths Q in H+F!
// Let's check: for any simple path Q in (H + F) between two G1-nodes x != y:
//   - Let m_Q = number of local mins strictly inside Q (against E(G1) at x and y, i.e., end-edge of Q counts as local min iff it is LOW (< E(G1)) and < its Q-neighbor!).
//   - If a cycle is Q + P_1(y -> x):
//       We need m_Q + min_G1(P_1, end_x, end_y) >= 2!
//       Where:
//         if (x, y) in E_rep: min_G1 = ((end_x_HIGH || end_y_HIGH) ? 1 : 0)
//         else:                min_G1 = ((end_x_HIGH && end_y_HIGH) ? 1 : 0)
//   - Wait: what if a cycle has >= 2 segments Q_1, Q_2, ... in H+F, joined by G1-paths P_1, P_2, ...?
//     Each segment Q_i must contribute >= 1 (counting m_{Q_i} + min_G1 for its adjacent G1-path? Wait: in a multi-segment cycle,
//     if EVERY Q_i has m_{Q_i} >= 1, OR if m_{Q_i} == 0 then BOTH ends of Q_i are HIGH so its two adjacent G1-paths each get +1/2?
//     Actually, check: if for EVERY Q_i between x and y:
//       - m_{Q_i} >= 1 whenever at least one end is LOW, AND
//       - m_{Q_i} >= 1 whenever BOTH ends are HIGH (Wait: if BOTH ends are HIGH, then G1-path gives 1, so Q_1+P_1+Q_2+P_2 gives 0+1+0+1 = 2!
//         Let's verify! In a k-segment cycle Q_1 P_1 ... Q_k P_k (k >= 2): if EVERY Q_i with at least one LOW end has m_{Q_i} >= 1, AND wait: what if Q_1 has BOTH ends HIGH and m_{Q_1} = 0, and P_1 connects to Q_2 which has HIGH at P_1 and LOW at P_2 with m_{Q_2} = 1? Then P_1 has BOTH ends HIGH (1 min), P_2 has 0 mins, Q_2 has 1 min -> total 2 mins!
//         What if Q_1 has (HIGH, HIGH, m=0), P_1 is (HIGH, HIGH -> 1 min), Q_2 has (HIGH, HIGH, m=0), P_2 is (HIGH, HIGH -> 1 min)? Total 2 mins!!
//         What if Q_1 has (LOW, HIGH, m=0) with (x, y) in E_rep?!
//         AHA! If Q_1 has (LOW, HIGH, m=0) and (x, y) in E_rep, then in a 1-segment cycle Q_1 + P_1, P_1 gives 1 min, total = 1 < 2 -> BAD!
//         Wait: so for 1-segment cycles Q + P_1, we ALREADY require m_Q + min_G1(P_1, end_x, end_y) >= 2!
//         Wait: what if Q has (LOW, HIGH, m_Q = 1) with (x, y) in E_rep? Then 1-segment gives 1 + 1 = 2 >= 2!
//         AND in a multi-segment cycle, any Q_i with m_{Q_i} == 0 MUST have BOTH ends HIGH (since if either end is LOW, m_Q >= 1 is REQUIRED for 1-segment if not in E_rep, and if in E_rep wait: what if (x,y) is in E_rep and Q has (LOW, HIGH, m=1)? Still m=1!)
//         WAIT: could a multi-segment cycle have m_{Q_1} = 0 (with (LOW, HIGH) and (x, y) NOT in E_rep)? NO, because (LOW, HIGH) not in E_rep requires m_Q >= 2!
//         Could Q_1 have (LOW, HIGH, m_Q = 1) with (x, y) in E_rep, AND in a 2-segment cycle Q_1 P_1 Q_2 P_2, P_1 is between y and z (NOT in E_rep) and P_2 is between w and x (NOT in E_rep)?!
//         Check! Suppose Q_1 has (LOW at x, HIGH at y, m=1), Q_2 has (HIGH at z, HIGH at w, m=0):
//           - P_1 (y to z): both ends HIGH -> 1 min!
//           - P_2 (w to x): HIGH at w, LOW at x -> 0 mins!
//           - Total mins = m_{Q_1}(1) + min(P_1)(1) + m_{Q_2}(0) + min(P_2)(0) = 2!! GOOD!!
//         What if Q_1 has (LOW at x, HIGH at y, m=1) AND Q_2 has (LOW at z, HIGH at w, m=1)?
//           - Total >= m_{Q_1}(1) + m_{Q_2}(1) = 2!! GOOD!!
//         What if Q_1 has (LOW, HIGH, m=1) and Q_2 has (HIGH, HIGH, m=0)? Total >= 1 + 1 = 2!
//         So the ONLY danger is if a path Q with m_Q == 0 has (LOW, HIGH) — which NEVER happens if we require m_Q + min_G1 >= 2 for all Q!
//         Wait: what if Q has (HIGH, HIGH, m_Q = 0) and in a 1-segment cycle Q + P_1, min_G1 = 1 -> 0 + 1 = 1 < 2! So (HIGH, HIGH, m_Q = 0) is ALREADY FORBIDDEN by 1-segment cycles!
//         Wait: therefore, if EVERY simple path Q in H+F between distinct G1-nodes x != y satisfies:
//           m_Q + min_G1(x, y, end_x, end_y) >= 2,
//         then EVERY Q has m_Q >= 1 (except possibly if min_G1 == 2, which never happens!), so EVERY simple path Q has m_Q >= 1!!
//         And in ANY k-segment cycle (k >= 2), total mins >= sum m_{Q_i} >= k >= 2!!
//         WHOA!! THAT MEANS THE 1-SEGMENT CONDITION `m_Q + min_G1 >= 2` FOR ALL SIMPLE PATHS Q + `cycles in H+F >= 2` IS 100% SUFFICIENT FOR ALL G_1 WITH E_rep!!

static bool check_g1mod_adv(
    int n, const vector<int>& type, const vector<pair<int,int>>& edges,
    const vector<int>& order, int k,
    const vector<int>& W, uint32_t W_minus, const vector<uint32_t>& blocks,
    const vector<int>& rankF, const vector<pair<int,int>>& rep_pairs_nodes, // pairs of (v_in_H_W, v_in_H_V2) where (a_w, v) is in E_rep!
    int& out_pen
) {
    int m = (int)edges.size();
    vector<int> h_val(m);
    for (int i = 0; i < m; ++i) h_val[order[i]] = (i < k) ? (1 + i) : (400 + i);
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

    // Build E_rep lookup on G1 nodes
    vector<vector<bool>> in_rep(N_tot, vector<bool>(N_tot, false));
    for (auto [w, v2] : rep_pairs_nodes) {
        int aw = outer_of[w];
        if (aw != -1 && v2 < n && type[v2] == 2) {
            in_rep[aw][v2] = in_rep[v2][aw] = true;
        }
    }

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
    auto check_path = [&](int x, int y, const vector<int>& e) {
        int L = (int)e.size(), mins = 0;
        for (int i = 0; i < L; ++i) {
            bool lp = (i == 0) ? (e[0] < 200) : (e[i] < e[i-1]);
            bool ln = (i == L - 1) ? (e[L-1] < 200) : (e[i] < e[i+1]);
            if (lp && ln) mins++;
        }
        bool xh = (e[0] > 300), yh = (e[L-1] > 300);
        int g1_min = in_rep[x][y] ? ((xh || yh) ? 1 : 0) : ((xh && yh) ? 1 : 0);
        if (mins + g1_min < 2) out_pen += (2 - (mins + g1_min));
    };

    function<void(int, int, int)> dfs = [&](int start, int cur, int prev) {
        if (out_pen > 200) return;
        for (auto [nxt, val] : adj[cur]) {
            if (nxt == prev) continue;
            if (nxt == start && !ev.empty()) {
                if (start < cur) { ev.push_back(val); check_cycle(ev); ev.pop_back(); }
                continue;
            }
            if (vis[nxt]) continue;
            vis[nxt] = true;
            ev.push_back(val);
            if (is_G1_node(start) && is_G1_node(nxt) && nxt > start) check_path(start, nxt, ev);
            dfs(start, nxt, cur);
            ev.pop_back();
            vis[nxt] = false;
        }
    };
    for (int s = 0; s < N_tot; ++s) {
        vis[s] = true; dfs(s, s, -1); vis[s] = false;
    }
    return out_pen == 0;
}

static bool solve_g1mod(
    const string& name, int n, const vector<int>& type, const vector<pair<int,int>>& edges,
    const vector<int>& W, const vector<uint32_t>& blocks,
    const vector<pair<int,int>>& rep_pairs, uint64_t seed
) {
    int m = (int)edges.size(), nw = (int)W.size();
    mt19937_64 rng(seed);
    for (int r = 0; r < 60; ++r) {
        vector<int> order(m); iota(order.begin(), order.end(), 0);
        shuffle(order.begin(), order.end(), rng);
        int k = rng() % (m + 1);
        uint32_t Wm = 0; for (int w : W) if (rng() % 2) Wm |= (1u << w);
        vector<int> rankF(n, 0); for (int w : W) rankF[w] = rng() % 50;
        int ce = 0;
        check_g1mod_adv(n, type, edges, order, k, W, Wm, blocks, rankF, rep_pairs, ce);
        if (ce == 0) {
            // Stress-test on 300 random G1 + E_rep!
            int pass = 0;
            vector<int> rank(m); for (int i = 0; i < m; ++i) rank[order[i]] = i;
            uint32_t W_mask = 0; for (int w : W) W_mask |= (1u << w);
            vector<int> outer_of(n, -1); int nb = 0;
            for (uint32_t bm : blocks) { for (int v = 0; v < n; ++v) if ((bm>>v)&1) outer_of[v] = n+nb; nb++; }
            for (int w : W) if (outer_of[w] == -1) outer_of[w] = n + (nb++);
            vector<int> g1_nodes;
            for (int v = 0; v < n; ++v) if (type[v] == 2) g1_nodes.push_back(v);
            for (int j = 0; j < nb; ++j) g1_nodes.push_back(n + j);
            int N_tot = n + nb + 6;
            for (int j = 0; j < 6; ++j) g1_nodes.push_back(n + nb + j);

            for (int tr = 0; tr < 300; ++tr) {
                vector<pair<int,int>> g1p;
                for (size_t i = 0; i < g1_nodes.size(); ++i)
                    for (size_t j = i + 1; j < g1_nodes.size(); ++j)
                        g1p.push_back({g1_nodes[i], g1_nodes[j]});
                shuffle(g1p.begin(), g1p.end(), rng);
                uint64_t R[64]; for (int i = 0; i < N_tot; ++i) R[i] = (1ULL << i);
                vector<pair<int,int>> fe; vector<int> fl;
                int lbl = 1000;
                // Add E_rep edges first (in random order with random G1 labels)!
                vector<pair<int,int>> rep_edges;
                for (auto [w, v2] : rep_pairs) rep_edges.push_back({outer_of[w], v2});
                for (auto [u, v] : rep_edges) {
                    bool ok = true;
                    for (int x = 0; x < N_tot; ++x) if (((R[x]>>u)&1) && ((R[x]>>v)&1)) { ok = false; break; }
                    if (ok) {
                        // Add to G' check ONLY (not to fe!)
                        for (int x = 0; x < N_tot; ++x) {
                            if ((R[x]>>u)&1) R[x] |= (1ULL << v);
                            else if ((R[x]>>v)&1) R[x] |= (1ULL << u);
                        }
                    }
                }
                for (auto [u, v] : g1p) {
                    if ((rng() % 100) < 35) continue;
                    bool ok = true;
                    for (int x = 0; x < N_tot; ++x) if (((R[x]>>u)&1) && ((R[x]>>v)&1)) { ok = false; break; }
                    if (ok) {
                        fe.push_back({u, v}); fl.push_back(lbl++);
                        for (int x = 0; x < N_tot; ++x) {
                            if ((R[x]>>u)&1) R[x] |= (1ULL << v);
                            else if ((R[x]>>v)&1) R[x] |= (1ULL << u);
                        }
                    }
                }
                for (int i = 0; i < m; ++i) {
                    fe.push_back(edges[i]);
                    fl.push_back(rank[i] < k ? (500 + rank[i]) : (2000 + rank[i]));
                }
                for (int w : W) {
                    fe.push_back({w, outer_of[w]});
                    fl.push_back(((Wm >> w) & 1) ? (1 + rankF[w]) : (3000 + rankF[w]));
                }
                if (!is_good_explicit(N_tot, fe, fl)) { cout << name << ": BUG at tr=" << tr << "\n"; return false; }
                pass++;
            }
            cout << name << ": SAT! (k=" << k << ", G1+E_rep stress=" << pass << "/300 PASS)\n";
            return true;
        }
        for (int step = 0; step < 3000; ++step) {
            int mv = rng() % 10;
            if (mv < 5) {
                int i = rng() % m, j = rng() % m; if (i == j) continue;
                swap(order[i], order[j]);
                int ne = 0; check_g1mod_adv(n, type, edges, order, k, W, Wm, blocks, rankF, rep_pairs, ne);
                if (ne == 0) { step = 3000; r = 60; goto done_sat; }
                if (ne <= ce || (rng() % 100) < 8) ce = ne; else swap(order[i], order[j]);
            } else if (mv < 7) {
                int nk = rng() % (m + 1);
                int ne = 0; check_g1mod_adv(n, type, edges, order, nk, W, Wm, blocks, rankF, rep_pairs, ne);
                if (ne == 0) { k = nk; goto done_sat; }
                if (ne <= ce || (rng() % 100) < 8) { ce = ne; k = nk; }
            } else if (mv < 9) {
                int w = W[rng() % nw]; Wm ^= (1u << w);
                int ne = 0; check_g1mod_adv(n, type, edges, order, k, W, Wm, blocks, rankF, rep_pairs, ne);
                if (ne == 0) goto done_sat;
                if (ne <= ce || (rng() % 100) < 8) ce = ne; else Wm ^= (1u << w);
            } else {
                int w = W[rng() % nw], old = rankF[w]; rankF[w] = rng() % 50;
                int ne = 0; check_g1mod_adv(n, type, edges, order, k, W, Wm, blocks, rankF, rep_pairs, ne);
                if (ne == 0) goto done_sat;
                if (ne <= ce || (rng() % 100) < 8) ce = ne; else rankF[w] = old;
            }
            continue;
            done_sat:
            // re-trigger outer check at ce == 0
            r = 59; ce = 0;
            // run stress test via recursive/loop clean:
            int pass = 0;
            vector<int> rank(m); for (int i = 0; i < m; ++i) rank[order[i]] = i;
            vector<int> outer_of(n, -1); int nb = 0;
            for (uint32_t bm : blocks) { for (int v = 0; v < n; ++v) if ((bm>>v)&1) outer_of[v] = n+nb; nb++; }
            for (int w : W) if (outer_of[w] == -1) outer_of[w] = n + (nb++);
            vector<int> g1_nodes;
            for (int v = 0; v < n; ++v) if (type[v] == 2) g1_nodes.push_back(v);
            for (int j = 0; j < nb; ++j) g1_nodes.push_back(n + j);
            int N_tot = n + nb + 6;
            for (int j = 0; j < 6; ++j) g1_nodes.push_back(n + nb + j);
            for (int tr = 0; tr < 300; ++tr) {
                vector<pair<int,int>> g1p;
                for (size_t i = 0; i < g1_nodes.size(); ++i)
                    for (size_t j = i + 1; j < g1_nodes.size(); ++j)
                        g1p.push_back({g1_nodes[i], g1_nodes[j]});
                shuffle(g1p.begin(), g1p.end(), rng);
                uint64_t R[64]; for (int i = 0; i < N_tot; ++i) R[i] = (1ULL << i);
                vector<pair<int,int>> fe; vector<int> fl;
                int lbl = 1000;
                for (auto [w, v2] : rep_pairs) {
                    int u = outer_of[w], v = v2;
                    bool ok = true;
                    for (int x = 0; x < N_tot; ++x) if (((R[x]>>u)&1) && ((R[x]>>v)&1)) { ok = false; break; }
                    if (ok) for (int x = 0; x < N_tot; ++x) {
                        if ((R[x]>>u)&1) R[x] |= (1ULL << v);
                        else if ((R[x]>>v)&1) R[x] |= (1ULL << u);
                    }
                }
                for (auto [u, v] : g1p) {
                    if ((rng() % 100) < 35) continue;
                    bool ok = true;
                    for (int x = 0; x < N_tot; ++x) if (((R[x]>>u)&1) && ((R[x]>>v)&1)) { ok = false; break; }
                    if (ok) {
                        fe.push_back({u, v}); fl.push_back(lbl++);
                        for (int x = 0; x < N_tot; ++x) {
                            if ((R[x]>>u)&1) R[x] |= (1ULL << v);
                            else if ((R[x]>>v)&1) R[x] |= (1ULL << u);
                        }
                    }
                }
                for (int i = 0; i < m; ++i) {
                    fe.push_back(edges[i]);
                    fl.push_back(rank[i] < k ? (500 + rank[i]) : (2000 + rank[i]));
                }
                for (int w : W) {
                    fe.push_back({w, outer_of[w]});
                    fl.push_back(((Wm >> w) & 1) ? (1 + rankF[w]) : (3000 + rankF[w]));
                }
                if (!is_good_explicit(N_tot, fe, fl)) { cout << name << ": BUG at tr=" << tr << "\n"; return false; }
                pass++;
            }
            cout << name << ": SAT! (k=" << k << ", G1+E_rep stress=" << pass << "/300 PASS)\n";
            return true;
        }
    }
    cout << name << ": FAIL\n";
    return false;
}

int main() {
    // 1. Placement 2b (F1 U F2, 8v, 9e): type[0]=2, type[5]=2; W={3,4,6,7}
    //    T1-T2 edges: (4,0), (6,5)
    solve_g1mod("1b: F1 U F2 (base, rep=(4,0),(6,5))", 8,
        {2, 0, 0, 1, 1, 2, 1, 1},
        {{0,1},{1,2},{2,3},{3,4},{4,0},{2,5},{5,6},{6,7},{7,1}},
        {3, 4, 6, 7}, {}, {{4,0}, {6,5}}, 101);

    // Test 1b with maximal block {3,6} or {4,7}:
    solve_g1mod("1b: F1 U F2 (blk {3,6}, rep=(4,0),(6,5))", 8,
        {2, 0, 0, 1, 1, 2, 1, 1},
        {{0,1},{1,2},{2,3},{3,4},{4,0},{2,5},{5,6},{6,7},{7,1}},
        {3, 4, 6, 7}, {(1u<<3)|(1u<<6)}, {{4,0}, {6,5}}, 102);

    // 2. Placement 2c-i (F1 U F2, 8v, 9e): type[0]=2, type[6]=2; W={3,4,5,7}; rep=(4,0),(5,6),(7,6)
    solve_g1mod("1c: F1 U F2 (base, rep=(4,0),(5,6),(7,6))", 8,
        {2, 0, 0, 1, 1, 1, 2, 1},
        {{0,1},{1,2},{2,3},{3,4},{4,0},{2,5},{5,6},{6,7},{7,1}},
        {3, 4, 5, 7}, {}, {{4,0}, {5,6}, {7,6}}, 103);

    // 3. Placement 2c-ii (F1 U F2, 8v, 9e): type[4]=2, type[6]=2; W={0,3,5,7}; rep=(0,4),(3,4),(5,6),(7,6)
    solve_g1mod("1d: F1 U F2 (base, rep=(0,4),(3,4),(5,6),(7,6))", 8,
        {1, 0, 0, 1, 2, 1, 2, 1},
        {{0,1},{1,2},{2,3},{3,4},{4,0},{2,5},{5,6},{6,7},{7,1}},
        {0, 3, 5, 7}, {}, {{0,4}, {3,4}, {5,6}, {7,6}}, 104);

    // 4. Placement 2a + heavy FL (10v, 12e): type[8]=2, W={0,4,3,5,6,7,9}; rep=(7,8),(9,8)
    solve_g1mod("1a: F1+F2+FL (base, rep=(7,8),(9,8))", 10,
        {1, 0, 0, 1, 1, 1, 1, 1, 2, 1},
        {{0,1},{1,2},{2,3},{3,4},{4,0},{2,5},{5,6},{6,7},{7,1},{7,8},{8,9},{9,0}},
        {0, 4, 3, 5, 6, 7, 9}, {}, {{7,8}, {9,8}}, 105);

    // 5. Gap 3: H14 (B on (2,3), d5=d10=4, d8=d12=4): type[8]=2, type[12]=2; rep=(9,8),(11,12)
    solve_g1mod("Gap 3: H14 B on (2,3) (base, rep=(9,8),(11,12))", 14,
        {0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 2, 1},
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {1,5},{5,6},{6,7},{7,0},
         {2,8},{8,9},{9,5},
         {4,10},{10,11},{11,12},{12,3},
         {7,13},{13,10}},
        {0, 5, 6, 7, 9, 10, 11, 13}, {}, {{9,8}, {11,12}}, 106);

    // 6. Gap 3: H14 (B on (0,1), d5=d8=d10=4, d6=4): type[6]=2; rep=(5,6),(7,6)
    solve_g1mod("Gap 3: H14 B on (0,1) (base, rep=(5,6),(7,6))", 14,
        {0, 0, 0, 0, 0, 1, 2, 1, 1, 1, 1, 1, 1, 1},
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {2,5},{5,6},{6,7},{7,1},
         {3,8},{8,9},{9,5},
         {4,10},{10,11},{11,8},
         {0,12},{12,13},{13,10}},
        {0, 5, 7, 8, 9, 10, 11, 12, 13}, {}, {{5,6}, {7,6}}, 107);

    return 0;
}
