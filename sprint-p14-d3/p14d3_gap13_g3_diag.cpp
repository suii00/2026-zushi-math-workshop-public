// p14d3_gap13_g3_diag.cpp
#include <iostream>
#include <vector>
#include <algorithm>
#include <numeric>
#include <random>
#include <functional>
#include <cstdint>
using namespace std;

static bool test_6band_rep(
    const string& name, int n, const vector<int>& type, const vector<pair<int,int>>& edges,
    const vector<int>& W, const vector<pair<int,int>>& rep_pairs, uint64_t seed
) {
    int m = (int)edges.size();
    int nb = (int)W.size();
    int N_tot = n + nb;
    vector<int> outer_of(n, -1);
    for (int i = 0; i < nb; ++i) outer_of[W[i]] = n + i;
    auto is_G1_node = [&](int u) { return (u >= n) || (type[u] == 2); };
    vector<vector<bool>> in_rep(N_tot, vector<bool>(N_tot, false));
    for (auto [w, v2] : rep_pairs) in_rep[outer_of[w]][v2] = in_rep[v2][outer_of[w]] = true;

    auto eval = [&](const vector<int>& order, int k1, int k2, uint32_t Wm, const vector<int>& rankF) {
        vector<int> h_val(m);
        for (int i = 0; i < m; ++i) {
            if (i < k1) h_val[order[i]] = 100 + i;
            else if (i < k2) h_val[order[i]] = 400 + i;
            else h_val[order[i]] = 800 + i;
        }
        vector<vector<pair<int,int>>> adj(N_tot);
        for (int i = 0; i < m; ++i) {
            adj[edges[i].first].push_back({edges[i].second, h_val[i]});
            adj[edges[i].second].push_back({edges[i].first, h_val[i]});
        }
        for (int w : W) {
            int val = ((Wm >> w) & 1) ? (1 + rankF[w]) : (600 + rankF[w]);
            adj[w].push_back({outer_of[w], val});
            adj[outer_of[w]].push_back({w, val});
        }
        int pen = 0;
        vector<bool> vis(N_tot, false);
        vector<int> ev;
        function<void(int, int, int)> dfs = [&](int start, int cur, int prev) {
            if (pen > 100) return;
            for (auto [nxt, val] : adj[cur]) {
                if (nxt == prev) continue;
                if (nxt == start && !ev.empty()) {
                    if (start < cur) {
                        ev.push_back(val);
                        int L = (int)ev.size(), mins = 0;
                        for (int i = 0; i < L; ++i)
                            if (ev[i] < ev[(i+L-1)%L] && ev[i] < ev[(i+1)%L]) mins++;
                        if (mins < 2) pen += (2 - mins) * 10;
                        ev.pop_back();
                    }
                    continue;
                }
                if (vis[nxt]) continue;
                vis[nxt] = true;
                ev.push_back(val);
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
                dfs(start, nxt, cur);
                ev.pop_back();
                vis[nxt] = false;
            }
        };
        for (int s = 0; s < N_tot; ++s) { vis[s] = true; dfs(s, s, -1); vis[s] = false; }
        return pen;
    };

    mt19937_64 rng(seed);
    int best_pen = 999;
    for (int r = 0; r < 50; ++r) {
        vector<int> ord(m); iota(ord.begin(), ord.end(), 0);
        shuffle(ord.begin(), ord.end(), rng);
        int k1 = rng() % (m + 1), k2 = k1 + (rng() % (m - k1 + 1));
        uint32_t Wm = 0; for (int w : W) if (rng() % 2) Wm |= (1u << w);
        vector<int> rf(n, 0); for (int w : W) rf[w] = rng() % 10;
        int ce = eval(ord, k1, k2, Wm, rf);
        for (int s = 0; s < 2500; ++s) {
            if (ce < best_pen) best_pen = ce;
            if (best_pen == 0) { cout << name << ": SAT! (k1=" << k1 << " k2=" << k2 << ")\n"; return true; }
            int mv = rng() % 10;
            if (mv < 5) {
                int i = rng() % m, j = rng() % m; if (i == j) continue;
                swap(ord[i], ord[j]);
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
    cout << name << ": FAIL (best_pen=" << best_pen << ")\n";
    return false;
}

int main() {
    // Gap 3 (B on (2,3), proper 4 spokes at 0): 15 vertices!
    //   F=(0,1,2,3,4), N1=(0,1,5,6,7)[d5=4], N2=(1,2,8,9,5)[d5=4,d8=4],
    //   N4=(4,0,14,13,10)[d10=4], N3=(3,4,10,11,12)[d10=4,d12=4].
    //   Type-2: 8 and 12. Type-1: 5,6,7,9,10,11,13,14.
    test_6band_rep("Gap 3 B on (2,3) [rep={9-8, 5-8, 11-12, 10-12}]", 15,
        {0, 0,0,0,0, 1,1,1, 2,1, 1,1,2, 1,1},
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {1,5},{5,6},{6,7},{7,0},
         {2,8},{8,9},{9,5},
         {4,10},{10,11},{11,12},{12,3},
         {10,13},{13,14},{14,0}},
        {5,6,7,9,10,11,13,14}, {{9,8},{5,8},{11,12},{10,12}}, 101);

    // Gap 3 (B on (0,1), proper 4 spokes at 0 -> deg_H(0)=3, ext=1!):
    //   F=(0,1,2,3,4), N1=(1,2,5,6,7)[d5=4,d6=4], N2=(2,3,8,9,5)[d5=4,d8=4],
    //   N3=(3,4,10,11,8)[d8=4,d10=4], N4=(4,0,12,13,10)[d0=4,d10=4].
    //   Type-2: 6. Type-1: 0,5,7,8,9,10,11,12,13.
    test_6band_rep("Gap 3 B on (0,1) [rep={5-6, 7-6}]", 14,
        {1, 0,0,0,0, 1,2,1, 1,1, 1,1, 1,1},
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {2,5},{5,6},{6,7},{7,1},
         {3,8},{8,9},{9,5},
         {4,10},{10,11},{11,8},
         {0,12},{12,13},{13,10}},
        {0,5,7,8,9,10,11,12,13}, {{5,6},{7,6}}, 102);

    return 0;
}
