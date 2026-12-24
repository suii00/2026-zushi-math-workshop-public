#include "fs_solver.hpp"
#include <iostream>
#include <vector>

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
    // 4 pockets of K_{3,3}-e attached to {24(H), 25(I)}: n = 26, |H| = 13, |I| = 13
    int n = 26;
    Graph g(n);
    for (int p = 0; p < 4; ++p) {
        int h0 = 3 * p, i0 = 12 + 3 * p;
        for (int a = 0; a < 3; ++a)
            for (int b = 0; b < 3; ++b)
                if (!(a == 0 && b == 0)) g.add_edge(h0 + a, i0 + b);
        g.add_edge(h0, 25);
        g.add_edge(24, i0);
    }
    uint32_t H_mask = ((1u << 12) - 1) | (1u << 24);
    uint32_t I_mask = (((1u << 12) - 1) << 12) | (1u << 25);
    int fails = 0;
    for (int h = 0; h < n; ++h) {
        if (((I_mask >> h) & 1) && !has_single_hole_walk(g, H_mask, I_mask, h)) {
            fails++;
        }
    }
    std::cout << "4-pocket K33-e (n=26, cubic 2-conn bip): shw_fails=" << fails << "/13\n";
    return 0;
}
