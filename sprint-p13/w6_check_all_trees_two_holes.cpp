#include "fs_solver.hpp"
#include <iostream>
#include <random>
#include <vector>

int exact_fs_two(FsSolver& solver, const Graph& g, int u, int v) {
    const int n = g.n;
    if (n <= 2) return 0;
    solver.ensure_size(n);
    size_t words = (size_t{1} << n) / 64;
    if (words == 0) words = 1;
    std::memset(solver.vis.data(), 0, words * sizeof(uint64_t));
    uint32_t adj32[32];
    for (int i = 0; i < n; ++i) adj32[i] = (uint32_t)g.adj[i];
    const uint32_t full = (1u << n) - 1;
    auto is_indep = [&](uint32_t s) {
        uint32_t m = s;
        while (m) { int x = std::countr_zero(m); m &= m - 1; if (adj32[x] & s) return false; }
        return true;
    };
    uint32_t s0 = full ^ (1u << u) ^ (1u << v);
    if (is_indep(s0)) return n - 2;
    solver.vis[s0 >> 6] |= (1ull << (s0 & 63));
    solver.cur_layer.clear();
    solver.cur_layer.push_back(s0);
    for (int k = n - 2; k >= 2; --k) {
        solver.next_layer.clear();
        for (uint32_t s : solver.cur_layer) {
            uint32_t pegs = s, holes = full ^ s;
            while (pegs) {
                int y = std::countr_zero(pegs); pegs &= pegs - 1;
                uint32_t xm = adj32[y] & s, zm = adj32[y] & holes;
                if (!xm || !zm) continue;
                uint32_t base = s ^ (1u << y);
                while (xm) {
                    int x = std::countr_zero(xm); xm &= xm - 1;
                    uint32_t bx = base ^ (1u << x);
                    uint32_t zm2 = zm;
                    while (zm2) {
                        int z = std::countr_zero(zm2); zm2 &= zm2 - 1;
                        uint32_t ns = bx | (1u << z);
                        uint64_t bit = 1ull << (ns & 63);
                        if (!(solver.vis[ns >> 6] & bit)) {
                            solver.vis[ns >> 6] |= bit;
                            if (is_indep(ns)) return k - 1;
                            solver.next_layer.push_back(ns);
                        }
                    }
                }
            }
        }
        solver.cur_layer.swap(solver.next_layer);
        if (solver.cur_layer.empty()) break;
    }
    return 1;
}

int main() {
    FsSolver solver;
    // Exhaustive all labeled trees for n=3..7 via Prufer sequences
    for (int n = 3; n <= 7; ++n) {
        long long total = 1;
        for (int i = 0; i < n - 2; ++i) total *= n;
        int min_diff = 100;
        for (long long code = 0; code < total; ++code) {
            std::vector<int> prufer(n - 2), deg(n, 1);
            long long tmp = code;
            for (int i = 0; i < n - 2; ++i) {
                prufer[i] = (int)(tmp % n);
                tmp /= n;
                deg[prufer[i]]++;
            }
            Graph g(n);
            for (int x : prufer) {
                for (int i = 0; i < n; ++i) {
                    if (deg[i] == 1) {
                        g.add_edge(i, x);
                        deg[i]--;
                        deg[x]--;
                        break;
                    }
                }
            }
            int u = -1, v = -1;
            for (int i = 0; i < n; ++i) if (deg[i] == 1) { if (u == -1) u = i; else v = i; }
            g.add_edge(u, v);

            int a = exact_alpha(g);
            for (int a_v = 0; a_v < n; ++a_v) {
                for (int b_v = a_v + 1; b_v < n; ++b_v) {
                    int fs2 = exact_fs_two(solver, g, a_v, b_v);
                    int diff = 2 * fs2 - a;
                    if (diff < min_diff) min_diff = diff;
                    if (diff < -1) {
                        std::cout << "FAIL n=" << n << " diff=" << diff << " uv=" << a_v << "," << b_v << "\n";
                        return 0;
                    }
                }
            }
        }
        std::cout << "Exhaustive labeled trees n=" << n << " (" << total << " trees): min(2*Fs({u,v}) - alpha) = " << min_diff << "\n";
    }

    // Now test specific extremal trees up to n=18: double-stars, spiders, subdivided stars, 2-level stars
    std::mt19937 rng(2026);
    int min_diff_rand = 100;
    for (int n = 8; n <= 18; ++n) {
        int trials = (n <= 14) ? 500 : 100;
        for (int t = 0; t < trials; ++t) {
            Graph g(n);
            if (t % 4 == 0) {
                // Subdivided star / spider
                int arms = std::uniform_int_distribution<int>(2, std::min(5, n - 1))(rng);
                for (int a = 1; a <= arms; ++a) g.add_edge(0, a);
                for (int v = arms + 1; v < n; ++v) g.add_edge(v, std::uniform_int_distribution<int>(1, v - 1)(rng));
            } else if (t % 4 == 1) {
                // Path with leaves
                int plen = std::uniform_int_distribution<int>(3, n)(rng);
                for (int i = 0; i + 1 < plen; ++i) g.add_edge(i, i + 1);
                for (int v = plen; v < n; ++v) g.add_edge(v, std::uniform_int_distribution<int>(0, plen - 1)(rng));
            } else if (t % 4 == 2) {
                // High alpha random tree (many leaves)
                for (int v = 1; v < n; ++v) g.add_edge(v, std::uniform_int_distribution<int>(0, v / 2)(rng));
            } else {
                for (int v = 1; v < n; ++v) g.add_edge(v, std::uniform_int_distribution<int>(0, v - 1)(rng));
            }
            int a = exact_alpha(g);
            for (int rep = 0; rep < 15; ++rep) {
                int u = std::uniform_int_distribution<int>(0, n - 1)(rng);
                int v = std::uniform_int_distribution<int>(0, n - 1)(rng);
                if (u == v) continue;
                int fs2 = exact_fs_two(solver, g, u, v);
                int diff = 2 * fs2 - a;
                if (diff < min_diff_rand) {
                    min_diff_rand = diff;
                    std::cout << "n=" << n << " a=" << a << " fs2=" << fs2 << " diff=" << diff << " uv=" << u << "," << v << " edges: ";
                    print_edges(g); std::cout << "\n";
                }
            }
        }
    }
    std::cout << "Random trees n=8..18 min(2*Fs({u,v}) - alpha) = " << min_diff_rand << "\n";
    return 0;
}
