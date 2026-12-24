#include "fs_solver.hpp"
#include <iostream>
#include <vector>

int main() {
    FsSolver solver;
    const int n = 7;
    std::vector<std::pair<int,int>> pairs;
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v)
            pairs.emplace_back(u, v);
    int M = (int)pairs.size();
    long long conn = 0, star_fail = 0, dagger_fail = 0, star_eq = 0;
    for (uint32_t mask = 0; mask < (1u << M); ++mask) {
        if (std::popcount(mask) < n - 1) continue;
        Graph g(n);
        for (int i = 0; i < M; ++i)
            if ((mask >> i) & 1) g.add_edge(pairs[i].first, pairs[i].second);
        if (!g.is_connected()) continue;
        conn++;
        int a = exact_alpha(g);
        int fsh[7];
        for (int h = 0; h < n; ++h) {
            fsh[h] = solver.exact_fs_hole(g, h);
            if (fsh[h] < a / 2) {
                dagger_fail++;
                if (dagger_fail <= 5) {
                    std::cout << "DAGGER FAIL n=7 h=" << h << " fs=" << fsh[h] << " alpha=" << a << " edges: ";
                    print_edges(g); std::cout << "\n";
                }
            }
        }
        for (auto [u, v] : pairs) {
            if (g.has_edge(u, v)) {
                if (fsh[u] + fsh[v] < a) {
                    star_fail++;
                    if (star_fail <= 5) {
                        std::cout << "STAR FAIL n=7 edge " << u << "-" << v << " sum=" << fsh[u]+fsh[v] << " alpha=" << a << " edges: ";
                        print_edges(g); std::cout << "\n";
                    }
                } else if (fsh[u] + fsh[v] == a) {
                    star_eq++;
                }
            }
        }
    }
    std::cout << "Exhaustive n=7: conn=" << conn
              << " star_fail=" << star_fail
              << " dagger_fail=" << dagger_fail
              << " star_eq=" << star_eq << "\n";
    return 0;
}
