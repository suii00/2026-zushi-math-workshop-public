#include "fs_solver.hpp"
#include <chrono>
#include <iostream>
#include <random>
#include <vector>

// Exact Fs(G, {u, v})
int exact_fs_two(FsSolver& solver, const Graph& g, int u, int v) {
    const int n = g.n;
    if (n <= 2) return 0;
    solver.ensure_size(n);
    size_t words = (size_t{1} << n) / 64;
    if (words == 0) words = 1;
    std::memset(solver.vis.data(), 0, words * sizeof(uint64_t));

    uint32_t adj32[32];
    for (int i = 0; i < n; ++i) adj32[i] = static_cast<uint32_t>(g.adj[i]);
    const uint32_t full = (uint32_t{1} << n) - 1;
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

int exact_fs_no_Nr(FsSolver& solver, const Graph& g, int r) {
    const int n = g.n;
    solver.ensure_size(n);
    size_t words = (size_t{1} << n) / 64;
    if (words == 0) words = 1;
    std::memset(solver.vis.data(), 0, words * sizeof(uint64_t));
    uint32_t adj32[32];
    for (int i = 0; i < n; ++i) adj32[i] = static_cast<uint32_t>(g.adj[i]);
    const uint32_t full = (uint32_t{1} << n) - 1;
    const uint32_t Nr = adj32[r] | (1u << r);
    auto is_indep = [&](uint32_t s) {
        uint32_t m = s;
        while (m) { int x = std::countr_zero(m); m &= m - 1; if (adj32[x] & s) return false; }
        return true;
    };
    uint32_t s0 = full ^ (1u << r);
    solver.vis[s0 >> 6] |= (1ull << (s0 & 63));
    solver.cur_layer.clear();
    solver.cur_layer.push_back(s0);
    int best = -1;
    for (int k = n - 1; k >= 1; --k) {
        solver.next_layer.clear();
        for (uint32_t s : solver.cur_layer) {
            if (is_indep(s)) {
                if ((s & Nr) == 0) return k;
                continue;
            }
            if (k == 1) continue;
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
                            solver.next_layer.push_back(ns);
                        }
                    }
                }
            }
        }
        solver.cur_layer.swap(solver.next_layer);
        if (solver.cur_layer.empty()) break;
    }
    return best;
}

struct Stats {
    long long count = 0;
    long long fail_regs = 0;
    long long fail_star = 0;
    long long fail_p2 = 0;
    long long fail_p3 = 0;
    long long fail_d2 = 0;
    long long fail_d3 = 0;
    long long l1_cases = 0;
    long long fail_l1 = 0;
    long long fail_l2 = 0;
    long long fail_l2_deg2 = 0;
};

void check_graph(FsSolver& solver, const Graph& g, Stats& st, const char* label, bool verbose = true) {
    st.count++;
    const int n = g.n;
    int a = exact_alpha(g);
    int fsh[32];
    int best_fs = 0;
    for (int r = 0; r < n; ++r) {
        fsh[r] = solver.exact_fs_hole(g, r);
        if (fsh[r] > best_fs) best_fs = fsh[r];
        if (2 * fsh[r] < a - 1) {
            st.fail_p3++;
            if (verbose && st.fail_p3 <= 5) {
                std::cout << "[" << label << "] FAIL P3 n=" << n << " a=" << a << " r=" << r << " fs=" << fsh[r] << " edges: ";
                print_edges(g); std::cout << "\n";
            }
        }
    }
    if (best_fs < (a + 1) / 2) {
        st.fail_regs++;
        if (verbose && st.fail_regs <= 5) {
            std::cout << "[" << label << "] FAIL REGS n=" << n << " a=" << a << " fs=" << best_fs << " edges: ";
            print_edges(g); std::cout << "\n";
        }
    }
    for (int r = 0; r < n; ++r) {
        bool ok_p2 = false;
        for (int w = 0; w < n; ++w) {
            if (g.has_edge(r, w) && fsh[r] + fsh[w] >= a + 1) { ok_p2 = true; break; }
        }
        if (!ok_p2) {
            st.fail_p2++;
            if (verbose && st.fail_p2 <= 8) {
                std::cout << "[" << label << "] FAIL P2 n=" << n << " a=" << a << " r=" << r << " fs=" << fsh[r] << " edges: ";
                print_edges(g); std::cout << "\n";
            }
        }
    }
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (!g.has_edge(u, v)) continue;
            if (fsh[u] + fsh[v] < a) {
                st.fail_star++;
                if (verbose && st.fail_star <= 5) {
                    std::cout << "[" << label << "] FAIL STAR n=" << n << " a=" << a << " uv=" << u << "-" << v
                              << " fsu=" << fsh[u] << " fsv=" << fsh[v] << " edges: ";
                    print_edges(g); std::cout << "\n";
                }
            }
            int d2 = exact_fs_two(solver, g, u, v);
            if (2 * d2 < a - 1) {
                st.fail_d2++;
                if (verbose && st.fail_d2 <= 5) {
                    std::cout << "[" << label << "] FAIL D2 n=" << n << " a=" << a << " uv=" << u << "-" << v << " d2=" << d2 << " edges: ";
                    print_edges(g); std::cout << "\n";
                }
            }
            if (fsh[u] + d2 < a || fsh[v] + d2 < a) {
                st.fail_d3++;
                if (verbose && st.fail_d3 <= 5) {
                    std::cout << "[" << label << "] FAIL D3 n=" << n << " a=" << a << " uv=" << u << "-" << v
                              << " fsu=" << fsh[u] << " fsv=" << fsh[v] << " d2=" << d2 << " edges: ";
                    print_edges(g); std::cout << "\n";
                }
            }
        }
    }
    for (int r = 0; r < n; ++r) {
        Graph gm(n - 1);
        for (int u = 0; u < n; ++u) if (u != r)
            for (int v = u + 1; v < n; ++v) if (v != r && g.has_edge(u, v))
                gm.add_edge(u - (u > r), v - (v > r));
        int am = exact_alpha(gm);
        if (a == am + 1) {
            st.l1_cases++;
            if (fsh[r] < (a + 1) / 2) {
                st.fail_l1++;
                if (verbose && st.fail_l1 <= 5) {
                    std::cout << "[" << label << "] FAIL L1 n=" << n << " a=" << a << " r=" << r << " fs=" << fsh[r] << " edges: ";
                    print_edges(g); std::cout << "\n";
                }
            }
            int l2 = exact_fs_no_Nr(solver, g, r);
            if (l2 < (am + 1) / 2) {
                st.fail_l2++;
                if (std::popcount(g.adj[r]) >= 2) {
                    st.fail_l2_deg2++;
                    if (verbose && st.fail_l2_deg2 <= 5) {
                        std::cout << "[" << label << "] FAIL L2(deg>=2) n=" << n << " a=" << a << " am=" << am
                                  << " r=" << r << " l2=" << l2 << " edges: ";
                        print_edges(g); std::cout << "\n";
                    }
                }
            }
        }
    }
}

Graph random_unicyclic(int n, int cycle_len, std::mt19937& rng) {
    Graph g(n);
    for (int i = 0; i < cycle_len; ++i) g.add_edge(i, (i + 1) % cycle_len);
    for (int v = cycle_len; v < n; ++v) {
        int p = std::uniform_int_distribution<int>(0, v - 1)(rng);
        g.add_edge(v, p);
    }
    return g;
}

Graph random_cactus(int n, std::mt19937& rng) {
    Graph g(n);
    int cur = 1;
    while (cur < n) {
        int rem = n - cur;
        int attach = std::uniform_int_distribution<int>(0, cur - 1)(rng);
        if (rem >= 2 && std::uniform_int_distribution<int>(0, 2)(rng) != 0) {
            int max_add = std::min(rem, 6);
            int k = std::uniform_int_distribution<int>(2, max_add)(rng); // cycle of size k+1
            int prev = attach;
            for (int i = 0; i < k; ++i) {
                g.add_edge(prev, cur);
                prev = cur++;
            }
            g.add_edge(prev, attach);
        } else {
            g.add_edge(attach, cur++);
        }
    }
    return g;
}

int main() {
    FsSolver solver;
    std::cout << "=== 1. Cycles C_m (m=3..18) ===\n";
    for (int m = 3; m <= 18; ++m) {
        Graph g(m);
        for (int i = 0; i < m; ++i) g.add_edge(i, (i + 1) % m);
        int a = exact_alpha(g);
        int fs0 = solver.exact_fs_hole(g, 0);
        int d2 = exact_fs_two(solver, g, 0, 1);
        std::cout << "C_" << m << ": alpha=" << a << " Fs(0)=" << fs0 << " 2Fs=" << 2 * fs0
                  << " Fs(0,1)=" << d2 << " (P2=" << (2 * fs0 >= a + 1 ? "Y" : "N")
                  << ", star=" << (2 * fs0 >= a ? "Y" : "N") << ", d3=" << (fs0 + d2 >= a ? "Y" : "N") << ")\n";
    }

    std::mt19937 rng(42);
    Stats st_uni;
    std::cout << "\n=== 2. Specific Bridge A / C4 / C5 Unicyclic & Cactus Checks ===\n";
    // C4 - r - C4 (n=9)
    {
        Graph g(9);
        g.add_edge(0,1); g.add_edge(1,2); g.add_edge(2,3); g.add_edge(3,0);
        g.add_edge(4,5); g.add_edge(5,6); g.add_edge(6,7); g.add_edge(7,4);
        g.add_edge(8,0); g.add_edge(8,4);
        check_graph(solver, g, st_uni, "C4-r-C4");
    }
    // C4 U_r C4 (n=7)
    {
        Graph g(7);
        g.add_edge(0,1); g.add_edge(1,2); g.add_edge(2,3); g.add_edge(3,0);
        g.add_edge(0,4); g.add_edge(4,5); g.add_edge(5,6); g.add_edge(6,0);
        check_graph(solver, g, st_uni, "C4_U_C4");
    }
    // C4 + trees at multiple vertices
    Stats st_c4_uni;
    for (int n = 5; n <= 16; ++n) {
        int trials = (n <= 12) ? 1000 : 300;
        for (int t = 0; t < trials; ++t) {
            Graph g = random_unicyclic(n, 4, rng);
            check_graph(solver, g, st_c4_uni, "Uni-C4");
        }
    }
    std::cout << "Uni-C4 (" << st_c4_uni.count << "): regs=" << st_c4_uni.fail_regs
              << " star=" << st_c4_uni.fail_star << " p2=" << st_c4_uni.fail_p2
              << " p3=" << st_c4_uni.fail_p3 << " d2=" << st_c4_uni.fail_d2
              << " d3=" << st_c4_uni.fail_d3 << " l1=" << st_c4_uni.fail_l1
              << " l2_deg2=" << st_c4_uni.fail_l2_deg2 << "\n";

    Stats st_all_uni;
    for (int n = 4; n <= 16; ++n) {
        int trials = (n <= 12) ? 1000 : 300;
        for (int t = 0; t < trials; ++t) {
            int clen = std::uniform_int_distribution<int>(3, std::min(n, 10))(rng);
            Graph g = random_unicyclic(n, clen, rng);
            check_graph(solver, g, st_all_uni, "Uni-all");
        }
    }
    std::cout << "Uni-all (" << st_all_uni.count << "): regs=" << st_all_uni.fail_regs
              << " star=" << st_all_uni.fail_star << " p2=" << st_all_uni.fail_p2
              << " p3=" << st_all_uni.fail_p3 << " d2=" << st_all_uni.fail_d2
              << " d3=" << st_all_uni.fail_d3 << " l1=" << st_all_uni.fail_l1
              << " l2_deg2=" << st_all_uni.fail_l2_deg2 << "\n";

    Stats st_cactus;
    for (int n = 4; n <= 16; ++n) {
        int trials = (n <= 12) ? 1000 : 300;
        for (int t = 0; t < trials; ++t) {
            Graph g = random_cactus(n, rng);
            check_graph(solver, g, st_cactus, "Cactus");
        }
    }
    std::cout << "Cactus (" << st_cactus.count << "): regs=" << st_cactus.fail_regs
              << " star=" << st_cactus.fail_star << " p2=" << st_cactus.fail_p2
              << " p3=" << st_cactus.fail_p3 << " d2=" << st_cactus.fail_d2
              << " d3=" << st_cactus.fail_d3 << " l1=" << st_cactus.fail_l1
              << " l2_deg2=" << st_cactus.fail_l2_deg2 << "\n";

    return 0;
}
