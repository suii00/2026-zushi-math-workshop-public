// p14d3_gap13_enum.cpp
// Exhaustively enumerate neutral-face ring configurations for:
//   - Gap 1b, 1c, 1d (6 surrounding 5-faces around F1 U F2)
//   - Gap 3 (4 surrounding 5-faces around F=(4,3^4) for all 3 edge locations of B: (0,1), (1,2), (2,3))
// Classify: (i) clean 1-islands / CandA-eligible, vs (ii) T1-T2 irreducible core!
// Test all clean CandA-eligible configurations (including ALL chord sets for 1-islands / CandA)!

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
        paths_22.clear(); paths_12.clear(); all_w_paths.clear();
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
    uint64_t seed
) {
    int m = (int)chk.edges.size(), nw = (int)W.size();
    mt19937_64 rng(seed);
    for (int r = 0; r < 25; ++r) {
        vector<int> ord(m); iota(ord.begin(), ord.end(), 0);
        shuffle(ord.begin(), ord.end(), rng);
        int k = rng() % (m + 1);
        uint32_t Wm = 0, Wp = 0;
        for (int w : W) { if (rng() % 2) Wm |= (1u << w); else Wp |= (1u << w); }
        int ce = chk.penalty(ord, k, Wm, Wp, blocks);
        for (int s = 0; s < 2000; ++s) {
            if (ce == 0) return true;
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

// Enumerate all degree assignments (3 or 4) on the outer vertices of H_18 such that
// each of the 6 surrounding 5-faces is neutral ((4,3,4,3,3) or (4,4,3,3,3)),
// and T4 is respected on shared (4,4)-edges? Wait: we don't even have to restrict by T4 yet,
// let's see ALL neutral 6-face rings around 1b, 1c, 1d!
int main() {
    // H_18 topology:
    //   0..7: F1=(0,1,2,3,4), F2=(1,2,5,6,7)
    //   FL=(0,1,7,8,9), F67=(6,7,8,10,11), F56=(5,6,11,12,13), FR=(3,2,5,13,14), F34=(4,3,14,15,16), F04=(0,4,16,17,9)
    // Outer vertices in 8..17: 10 vertices! (8,9,10,11,12,13,14,15,16,17).
    // Note: in 1b/1c/1d, deg(1)=deg(2)=deg(3)=deg(7)=3 (and subset of {0,4,5,6} are 4).
    int n18 = 18;
    vector<pair<int,int>> e18 = {
        {0,1},{1,2},{2,3},{3,4},{4,0},{2,5},{5,6},{6,7},{7,1},
        {7,8},{8,9},{9,0},
        {8,10},{10,11},{11,6},
        {11,12},{12,13},{13,5},
        {13,14},{14,3},
        {14,15},{15,16},{16,4},
        {16,17},{17,9}
    };
    vector<int> degH18(18, 0);
    for (auto [u, v] : e18) { degH18[u]++; degH18[v]++; }

    vector<vector<int>> ring6 = {
        {0,1,7,8,9}, {6,7,8,10,11}, {5,6,11,12,13}, {3,2,5,13,14}, {4,3,14,15,16}, {0,4,16,17,9}
    };

    for (auto [name, vA, vB] : vector<tuple<string,int,int>>{
        {"1b (d0=4,d5=4)", 0, 5},
        {"1c (d0=4,d6=4)", 0, 6},
        {"1d (d4=4,d6=4)", 4, 6}
    }) {
        int total_neutral = 0, clean_1isl = 0, clean_candA = 0, dirty_t12 = 0, candA_sat = 0;
        int min_t12 = 999;
        for (int mask = 0; mask < (1 << 10); ++mask) {
            vector<int> degG(18, 3);
            degG[vA] = 4; degG[vB] = 4;
            for (int i = 0; i < 10; ++i) if ((mask >> i) & 1) degG[8 + i] = 4;
            // Check each face in ring6 has EXACTLY two 4-vertices (so neutral (4,3,4,3,3) or (4,4,3,3,3)):
            bool all_neutral = true;
            for (const auto& f : ring6) {
                int c4 = 0;
                for (int v : f) if (degG[v] == 4) c4++;
                if (c4 != 2) { all_neutral = false; break; }
            }
            if (!all_neutral) continue;
            total_neutral++;

            vector<int> type(18, 0);
            for (int v = 0; v < 18; ++v) type[v] = degG[v] - degH18[v];
            int t2_cnt = 0;
            for (int v = 0; v < 18; ++v) if (type[v] >= 2) t2_cnt++;
            CandAChecker chk;
            bool ok = chk.init(18, type, e18);
            if (!ok) {
                dirty_t12++;
                // count T1-T2 edges
                int t12 = 0;
                for (auto [u, v] : e18)
                    if ((type[u] == 1 && type[v] >= 2) || (type[v] == 1 && type[u] >= 2)) t12++;
                if (t12 > 0 && t12 < min_t12) min_t12 = t12;
            } else if (t2_cnt == 0) {
                clean_1isl++;
            } else {
                clean_candA++;
                vector<int> W;
                for (int v = 0; v < 18; ++v) if (type[v] == 1) W.push_back(v);
                if (solve_candA_sa(chk, W, {}, 500 + total_neutral)) candA_sat++;
            }
        }
        cout << name << ": total_neutral=" << total_neutral
             << " | clean_1isl=" << clean_1isl
             << " clean_CandA(base SAT)=" << candA_sat << "/" << clean_candA
             << " | dirty(T1-T2/dist2)=" << dirty_t12
             << " (min T1-T2 in dirty=" << min_t12 << ")\n";
    }

    // Now do the EXACT same enumeration for Gap 3: H14 (5-face F=(0,1,2,3,4) [d0=4] + 4 neutral 5-faces)
    // Wait: let's check ALL 3 locations of B:
    //   Case (i): B on (2,3) -> N1=(0,1,5,6,7), N2=(1,2,8,9,5), N3=(3,4,10,11,12), N4=(4,0,7,13,10) -> wait: 7 is shared N1-N4, 10 shared N4-N3?
    //   Wait: around F=(0,1,2,3,4):
    //     N1 on (0,1): (0, 1, 5, 6, 7) -> 7 adj 0, 5 adj 1
    //     N2 on (1,2): (1, 2, 8, 9, 5) -> 5 adj 1, 8 adj 2
    //     N3 on (3,4): (3, 4, 10, 11, 12) -> 10 adj 4, 12 adj 3
    //     N4 on (4,0): (4, 0, 7, 13, 10) -> 7 adj 0, 10 adj 4!
    //   Outer vertices in 5..13: 9 vertices!
    cout << "\n=== GAP 3: H_14 (4 NEUTRAL 5-FACES AROUND F) ===\n";
    vector<pair<int,int>> e14_23 = {
        {0,1},{1,2},{2,3},{3,4},{4,0},
        {1,5},{5,6},{6,7},{7,0},
        {2,8},{8,9},{9,5},
        {4,10},{10,11},{11,12},{12,3},
        {7,13},{13,10}
    };
    vector<int> degH14_23(14, 0);
    for (auto [u, v] : e14_23) { degH14_23[u]++; degH14_23[v]++; }
    vector<vector<int>> ring4_23 = {
        {0,1,5,6,7}, {1,2,8,9,5}, {3,4,10,11,12}, {4,0,7,13,10}
    };
    {
        int tot = 0, c1 = 0, ca = 0, cas = 0, dirty = 0;
        for (int mask = 0; mask < (1 << 9); ++mask) {
            vector<int> degG(14, 3); degG[0] = 4;
            for (int i = 0; i < 9; ++i) if ((mask >> i) & 1) degG[5 + i] = 4;
            bool ok = true;
            for (const auto& f : ring4_23) {
                int c4 = 0; for (int v : f) if (degG[v] == 4) c4++;
                if (c4 != 2) { ok = false; break; }
            }
            if (!ok) continue;
            tot++;
            vector<int> type(14, 0);
            for (int v = 0; v < 14; ++v) type[v] = degG[v] - degH14_23[v];
            int t2 = 0; for (int v = 0; v < 14; ++v) if (type[v] >= 2) t2++;
            CandAChecker chk;
            if (!chk.init(14, type, e14_23)) dirty++;
            else if (t2 == 0) c1++;
            else {
                ca++;
                vector<int> W; for (int v = 0; v < 14; ++v) if (type[v] == 1) W.push_back(v);
                if (solve_candA_sa(chk, W, {}, 900 + tot)) cas++;
            }
        }
        cout << "Gap 3 (B on (2,3)): total_neutral=" << tot
             << " | clean_1isl=" << c1 << " clean_CandA(base)=" << cas << "/" << ca
             << " | dirty=" << dirty << "\n";
    }

    // Gap 3 Case (ii): B on (0,1), N1..N4 on (1,2),(2,3),(3,4),(4,0):
    //   N1=(1,2,5,6,7), N2=(2,3,8,9,5), N3=(3,4,10,11,8), N4=(4,0,12,13,10)
    vector<pair<int,int>> e14_01 = {
        {0,1},{1,2},{2,3},{3,4},{4,0},
        {2,5},{5,6},{6,7},{7,1},
        {3,8},{8,9},{9,5},
        {4,10},{10,11},{11,8},
        {0,12},{12,13},{13,10}
    };
    vector<int> degH14_01(14, 0);
    for (auto [u, v] : e14_01) { degH14_01[u]++; degH14_01[v]++; }
    vector<vector<int>> ring4_01 = {
        {1,2,5,6,7}, {2,3,8,9,5}, {3,4,10,11,8}, {4,0,12,13,10}
    };
    {
        int tot = 0, c1 = 0, ca = 0, cas = 0, dirty = 0;
        for (int mask = 0; mask < (1 << 9); ++mask) {
            vector<int> degG(14, 3); degG[0] = 4;
            for (int i = 0; i < 9; ++i) if ((mask >> i) & 1) degG[5 + i] = 4;
            bool ok = true;
            for (const auto& f : ring4_01) {
                int c4 = 0; for (int v : f) if (degG[v] == 4) c4++;
                if (c4 != 2) { ok = false; break; }
            }
            if (!ok) continue;
            tot++;
            vector<int> type(14, 0);
            for (int v = 0; v < 14; ++v) type[v] = degG[v] - degH14_01[v];
            int t2 = 0; for (int v = 0; v < 14; ++v) if (type[v] >= 2) t2++;
            CandAChecker chk;
            if (!chk.init(14, type, e14_01)) dirty++;
            else if (t2 == 0) c1++;
            else {
                ca++;
                vector<int> W; for (int v = 0; v < 14; ++v) if (type[v] == 1) W.push_back(v);
                if (solve_candA_sa(chk, W, {}, 1200 + tot)) cas++;
            }
        }
        cout << "Gap 3 (B on (0,1)): total_neutral=" << tot
             << " | clean_1isl=" << c1 << " clean_CandA(base)=" << cas << "/" << ca
             << " | dirty=" << dirty << "\n";
    }

    // Gap 3 Case (iii): B on (1,2), N1..N4 on (0,1),(4,0),(3,4),(2,3):
    //   N1=(0,1,5,6,7), N4=(4,0,7,8,9), N3=(3,4,9,10,11), N2=(2,3,11,12,13)
    vector<pair<int,int>> e14_12 = {
        {0,1},{1,2},{2,3},{3,4},{4,0},
        {1,5},{5,6},{6,7},{7,0},
        {7,8},{8,9},{9,4},
        {9,10},{10,11},{11,3},
        {11,12},{12,13},{13,2}
    };
    vector<int> degH14_12(14, 0);
    for (auto [u, v] : e14_12) { degH14_12[u]++; degH14_12[v]++; }
    vector<vector<int>> ring4_12 = {
        {0,1,5,6,7}, {4,0,7,8,9}, {3,4,9,10,11}, {2,3,11,12,13}
    };
    {
        int tot = 0, c1 = 0, ca = 0, cas = 0, dirty = 0;
        for (int mask = 0; mask < (1 << 9); ++mask) {
            vector<int> degG(14, 3); degG[0] = 4;
            for (int i = 0; i < 9; ++i) if ((mask >> i) & 1) degG[5 + i] = 4;
            bool ok = true;
            for (const auto& f : ring4_12) {
                int c4 = 0; for (int v : f) if (degG[v] == 4) c4++;
                if (c4 != 2) { ok = false; break; }
            }
            if (!ok) continue;
            tot++;
            vector<int> type(14, 0);
            for (int v = 0; v < 14; ++v) type[v] = degG[v] - degH14_12[v];
            int t2 = 0; for (int v = 0; v < 14; ++v) if (type[v] >= 2) t2++;
            CandAChecker chk;
            if (!chk.init(14, type, e14_12)) dirty++;
            else if (t2 == 0) c1++;
            else {
                ca++;
                vector<int> W; for (int v = 0; v < 14; ++v) if (type[v] == 1) W.push_back(v);
                if (solve_candA_sa(chk, W, {}, 1500 + tot)) cas++;
            }
        }
        cout << "Gap 3 (B on (1,2)): total_neutral=" << tot
             << " | clean_1isl=" << c1 << " clean_CandA(base)=" << cas << "/" << ca
             << " | dirty=" << dirty << "\n";
    }

    return 0;
}
