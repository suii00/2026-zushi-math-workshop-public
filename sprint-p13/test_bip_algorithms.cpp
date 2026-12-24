#include "fs_solver.hpp"
#include <iostream>
#include <random>
#include <vector>
#include <queue>

bool is_2connected(const Graph& g) {
    int n = g.n;
    if (n < 3) return false;
    for (int i = 0; i < n; ++i) if (std::popcount(g.adj[i]) < 2) return false;
    int tin[32], low[32], timer = 0;
    std::fill(tin, tin + n, -1);
    bool cut = false;
    auto dfs = [&](auto&& self, int u, int p) -> void {
        tin[u] = low[u] = timer++;
        int ch = 0;
        uint64_t m = g.adj[u];
        while (m) {
            int v = std::countr_zero(m); m &= m - 1;
            if (v == p) continue;
            if (tin[v] != -1) low[u] = std::min(low[u], tin[v]);
            else {
                ch++;
                self(self, v, u);
                if (cut) return;
                low[u] = std::min(low[u], low[v]);
                if (p != -1 && low[v] >= tin[u]) { cut = true; return; }
            }
        }
        if (p == -1 && ch > 1) cut = true;
    };
    dfs(dfs, 0, -1);
    if (cut) return false;
    for (int i = 0; i < n; ++i) if (tin[i] == -1) return false;
    return true;
}

// Check if there exists a single-hole walk ending at h:
// w0 - y1 - w1 - y2 - ... - yr - wr=h, where {y1..yr} = H, w_i in I, w_{i-1} != w_i.
// Equivalently, walking BACKWARDS from wr=h:
// At step t (from r down to 1): we are at vertex w in I, choose an unused y in H adj to w,
// and move to some w' in N(y) \ {w}.
// State: (used_H_mask, current_w_in_I).
bool has_single_hole_walk(const Graph& g, uint32_t H_mask, uint32_t I_mask, int h) {
    int r = std::popcount(H_mask);
    std::vector<int> H_verts, I_verts;
    for (int i = 0; i < g.n; ++i) {
        if ((H_mask >> i) & 1) H_verts.push_back(i);
        if ((I_mask >> i) & 1) I_verts.push_back(i);
    }
    int nI = I_verts.size();
    std::vector<int> idxI(g.n, -1);
    for (int i = 0; i < nI; ++i) idxI[I_verts[i]] = i;

    uint32_t R = 1u << r;
    std::vector<uint32_t> dp(R, 0); // bitmask of reachable w in I_verts
    dp[0] = 1u << idxI[h];
    for (uint32_t mask = 0; mask < R - 1; ++mask) {
        uint32_t wmask = dp[mask];
        if (!wmask) continue;
        for (int yi = 0; yi < r; ++yi) {
            if ((mask >> yi) & 1) continue;
            int y = H_verts[yi];
            uint32_t ny_I = 0;
            uint64_t adj_y = g.adj[y];
            while (adj_y) {
                int x = std::countr_zero(adj_y); adj_y &= adj_y - 1;
                if (idxI[x] != -1) ny_I |= (1u << idxI[x]);
            }
            uint32_t valid_w = wmask & ny_I;
            if (!valid_w) continue;
            // If >= 2 vertices in valid_w, we can reach ALL of ny_I!
            // If 1 vertex w in valid_w, we can reach ny_I \ {w}!
            if (std::popcount(valid_w) >= 2) {
                dp[mask | (1u << yi)] |= ny_I;
            } else {
                dp[mask | (1u << yi)] |= (ny_I ^ valid_w);
            }
        }
    }
    return dp[R - 1] != 0;
}

int main() {
    std::mt19937 rng(42);
    int total_2c_bip = 0, shw_fail = 0;
    // Test all n=4..8 exhaustive? No, exhaustive n<=8 bipartite with a<=4:
    // Let's generate random 2-conn bipartite graphs for n=6..14 and check single-hole walk!
    for (int n = 6; n <= 14; ++n) {
        int fails_n = 0, tot_n = 0;
        for (int trial = 0; trial < 2000; ++trial) {
            int h_sz = 2 + (rng() % (n / 2 - 1));
            int i_sz = n - h_sz;
            Graph g(n);
            for (int i = 0; i < h_sz; ++i) {
                g.add_edge(i, h_sz + (i % i_sz));
                g.add_edge(i, h_sz + ((i + 1) % i_sz));
            }
            for (int j = 0; j < i_sz; ++j) {
                if (std::popcount(g.adj[h_sz + j]) < 2) {
                    int u1 = rng() % h_sz, u2 = (u1 + 1 + rng() % (h_sz - 1)) % h_sz;
                    g.add_edge(u1, h_sz + j);
                    g.add_edge(u2, h_sz + j);
                }
            }
            int extra = rng() % n;
            for (int e = 0; e < extra; ++e) g.add_edge(rng() % h_sz, h_sz + (rng() % i_sz));
            if (!is_2connected(g) || exact_alpha(g) != i_sz) continue;
            tot_n++;
            total_2c_bip++;
            uint32_t H_mask = (1u << h_sz) - 1;
            uint32_t I_mask = ((1u << i_sz) - 1) << h_sz;
            bool ok = true;
            for (int h = h_sz; h < n; ++h) {
                if (!has_single_hole_walk(g, H_mask, I_mask, h)) {
                    ok = false;
                    if (shw_fail < 5) {
                        std::cout << "[SHW FAIL] n=" << n << " |H|=" << h_sz << " |I|=" << i_sz << " h=" << h << " edges: ";
                        for (int u = 0; u < h_sz; ++u)
                            for (int v = h_sz; v < n; ++v)
                                if (g.has_edge(u, v)) std::cout << u << "-" << v << " ";
                        std::cout << "\n";
                    }
                    break;
                }
            }
            if (!ok) { fails_n++; shw_fail++; }
        }
        std::cout << "n=" << n << ": tested=" << tot_n << " shw_fails=" << fails_n << "\n";
    }
    std::cout << "Total tested=" << total_2c_bip << " shw_fails=" << shw_fail << "\n";
    return 0;
}
