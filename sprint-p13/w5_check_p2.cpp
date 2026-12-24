#include "fs_solver.hpp"
#include <iostream>
#include <vector>

int main() {
    FsSolver solver;
    long long conn = 0, p2_fail = 0;
    for (int n = 2; n <= 6; ++n) {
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
            conn++;
            int a = exact_alpha(g);
            int fsh[10];
            for (int r = 0; r < n; ++r) fsh[r] = solver.exact_fs_hole(g, r);
            bool ok = true;
            int bad_r = -1;
            for (int r = 0; r < n; ++r) {
                bool has_w = false;
                for (int w = 0; w < n; ++w) {
                    if (g.has_edge(r, w) && fsh[r] + fsh[w] >= a + 1) {
                        has_w = true;
                        break;
                    }
                }
                if (!has_w) { ok = false; bad_r = r; break; }
            }
            if (!ok) {
                p2_fail++;
                std::cout << "[P2 FAIL] n=" << n << " m=" << g.edge_count()
                          << " alpha=" << a << " bad_r=" << bad_r << " Fs(bad_r)=" << fsh[bad_r]
                          << " edges: ";
                print_edges(g); std::cout << "\n";
            }
        }
    }
    std::cout << "Connected n<=6 (" << conn << "): P2 fail count = " << p2_fail << "\n";
    return 0;
}
