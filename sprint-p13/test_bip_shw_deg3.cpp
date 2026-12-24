#include "fs_solver.hpp"
#include <iostream>
#include <random>
#include <vector>
#include <numeric>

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
    std::vector<uint32_t> dp(R, 0);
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
            if (std::popcount(valid_w) >= 2) dp[mask | (1u << yi)] |= ny_I;
            else dp[mask | (1u << yi)] |= (ny_I ^ valid_w);
        }
    }
    return dp[R - 1] != 0;
}

int main() {
    std::mt19937 rng(42);
    // 1. Test 2-conn bipartite graphs where EVERY y in H has deg(y) >= 3 (and deg(x) >= 2)
    int tot = 0, fails = 0;
    for (int trial = 0; trial < 5000; ++trial) {
        int r = 3 + (trial % 7); // |H| = 3..9
        int i_sz = r + (rng() % 5); // |I| = r..r+4
        int n = r + i_sz;
        if (n > 20) continue;
        Graph g(n);
        for (int y = 0; y < r; ++y) {
            int d = 3 + (rng() % 2);
            if (d > i_sz) d = i_sz;
            std::vector<int> perm(i_sz);
            std::iota(perm.begin(), perm.end(), r);
            std::shuffle(perm.begin(), perm.end(), rng);
            for (int k = 0; k < d; ++k) g.add_edge(y, perm[k]);
        }
        // ensure deg(x) >= 2
        for (int x = r; x < n; ++x) {
            while (std::popcount(g.adj[x]) < 2) {
                g.add_edge(rng() % r, x);
            }
        }
        if (!is_2connected(g)) continue;
        // Check alpha == i_sz? Actually test even when I is smaller OR check Hall!
        tot++;
        uint32_t H_mask = (1u << r) - 1;
        uint32_t I_mask = ((1u << i_sz) - 1) << r;
        for (int h = r; h < n; ++h) {
            if (!has_single_hole_walk(g, H_mask, I_mask, h)) {
                fails++;
                if (fails <= 5) {
                    std::cout << "[DEG_H>=3 SHW FAIL] |H|=" << r << " |I|=" << i_sz << " h=" << h << " edges: ";
                    for (int u = 0; u < r; ++u)
                        for (int v = r; v < n; ++v)
                            if (g.has_edge(u, v)) std::cout << u << "-" << v << " ";
                    std::cout << "\n";
                }
                break;
            }
        }
    }
    std::cout << "2-conn bip with deg_H>=3 (random): tot=" << tot << " shw_fails=" << fails << "\n";

    // 2. Test 2-pocket K33-e (n=14) and 3-pocket K33-e (n=20)!
    {
        int n = 14;
        Graph g(n);
        for (int p = 0; p < 2; ++p) {
            int h0 = 3 * p, i0 = 6 + 3 * p;
            for (int a = 0; a < 3; ++a)
                for (int b = 0; b < 3; ++b)
                    if (!(a == 0 && b == 0)) g.add_edge(h0 + a, i0 + b);
            g.add_edge(h0, 13);
            g.add_edge(12, i0);
        }
        g.add_edge(12, 13);
        uint32_t H_mask = ((1u << 6) - 1) | (1u << 12);
        uint32_t I_mask = (((1u << 6) - 1) << 6) | (1u << 13);
        int f = 0;
        for (int h = 0; h < n; ++h) if (((I_mask >> h) & 1) && !has_single_hole_walk(g, H_mask, I_mask, h)) f++;
        std::cout << "2-pocket K33-e (n=14): shw_fails=" << f << "\n";
    }
    {
        // 3-pocket K33-e (n=20): H={0..8, 18}, I={9..17, 19}
        int n = 20;
        Graph g(n);
        for (int p = 0; p < 3; ++p) {
            int h0 = 3 * p, i0 = 9 + 3 * p;
            for (int a = 0; a < 3; ++a)
                for (int b = 0; b < 3; ++b)
                    if (!(a == 0 && b == 0)) g.add_edge(h0 + a, i0 + b);
            g.add_edge(h0, 19);
            g.add_edge(18, i0);
        }
        uint32_t H_mask = ((1u << 9) - 1) | (1u << 18);
        uint32_t I_mask = (((1u << 9) - 1) << 9) | (1u << 19);
        int f = 0;
        for (int h = 0; h < n; ++h) if (((I_mask >> h) & 1) && !has_single_hole_walk(g, H_mask, I_mask, h)) f++;
        std::cout << "3-pocket K33-e (n=20, cubic 2-conn bip!): shw_fails=" << f << "\n";
    }
    return 0;
}
