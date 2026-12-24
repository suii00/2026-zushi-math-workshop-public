#include "fs_solver.hpp"
#include <chrono>
#include <iostream>
#include <vector>

bool is_2connected(const Graph& g) {
    const int n = g.n;
    if (n < 3) return false;
    for (int i = 0; i < n; ++i)
        if (std::popcount(g.adj[i]) < 2) return false;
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
                ch++; self(self, v, u);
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

int main() {
    auto t0 = std::chrono::steady_clock::now();
    FsSolver solver;
    long long tot_conn = 0;
    long long fail_regs = 0, fail_l1 = 0, fail_star = 0, fail_p3 = 0;
    long long l1_cases = 0;

    for (int n = 2; n <= 7; ++n) {
        std::vector<std::pair<int,int>> pairs;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                pairs.emplace_back(u, v);
        int M = (int)pairs.size();
        for (uint32_t mask = 0; mask < (1u << M); ++mask) {
            if (std::popcount(mask) < n - 1) continue;
            Graph g(n);
            for (int i = 0; i < M; ++i)
                if ((mask >> i) & 1) g.add_edge(pairs[i].first, pairs[i].second);
            if (!g.is_connected()) continue;
            tot_conn++;
            int a = exact_alpha(g);
            int fsh[8];
            int best_fs = 0;
            for (int r = 0; r < n; ++r) {
                fsh[r] = solver.exact_fs_hole(g, r);
                if (fsh[r] > best_fs) best_fs = fsh[r];
                if (2 * fsh[r] < a - 1) fail_p3++;
            }
            if (best_fs < (a + 1) / 2) fail_regs++;
            for (auto [u, v] : pairs) {
                if (g.has_edge(u, v) && fsh[u] + fsh[v] < a) fail_star++;
            }
            // Check (L1)
            for (int r = 0; r < n; ++r) {
                Graph gm(n - 1);
                for (int u = 0; u < n; ++u) if (u != r)
                    for (int v = u + 1; v < n; ++v) if (v != r && g.has_edge(u, v))
                        gm.add_edge(u - (u > r), v - (v > r));
                int am = exact_alpha(gm);
                if (a == am + 1) {
                    l1_cases++;
                    if (fsh[r] < (a + 1) / 2) fail_l1++;
                }
            }
        }
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "Exhaustive connected n=2..7 (" << tot_conn << " graphs, " << sec << "s):\n"
              << "  fail_regs=" << fail_regs << " fail_star=" << fail_star
              << " fail_p3=" << fail_p3 << "\n"
              << "  L1 boundary pairs=" << l1_cases << " fail_l1=" << fail_l1 << "\n";
    return 0;
}
