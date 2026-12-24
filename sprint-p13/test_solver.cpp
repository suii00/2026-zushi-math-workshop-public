#include "fs_solver.hpp"
#include <cassert>
#include <chrono>
#include <iostream>
#include <random>

int main() {
    FsSolver solver;

    // K_2
    {
        Graph g(2);
        g.add_edge(0, 1);
        assert(exact_alpha(g) == 1);
        assert(solver.exact_fs(g) == 1);
    }
    // P_3
    {
        Graph g(3);
        g.add_edge(0, 1); g.add_edge(1, 2);
        assert(exact_alpha(g) == 2);
        assert(solver.exact_fs(g) == 2);
        assert(solver.exact_fs_hole(g, 0) == 1);
        assert(solver.exact_fs_hole(g, 1) == 2);
    }
    // C_4
    {
        Graph g(4);
        g.add_edge(0, 1); g.add_edge(1, 2); g.add_edge(2, 3); g.add_edge(3, 0);
        assert(exact_alpha(g) == 2);
        assert(solver.exact_fs(g) == 1);
    }
    // Banana tree d=4, k_i=1 (n=13): root=0, arms i=0..3: a_i=1+3i, b_i=2+3i, c_i=3+3i
    {
        Graph g(13);
        for (int i = 0; i < 4; ++i) {
            int a = 1 + 3*i, b = 2 + 3*i, c = 3 + 3*i;
            g.add_edge(0, a); g.add_edge(a, b); g.add_edge(b, c);
        }
        assert(exact_alpha(g) == 8);
        assert(solver.exact_fs_hole(g, 0) == 6);
        assert(solver.exact_fs_hole(g, 1) == 5);
        assert(solver.exact_fs_hole(g, 2) == 5);
        assert(solver.exact_fs_hole(g, 3) == 6);
        assert(solver.exact_fs(g) == 6);
    }
    // Banana tree d=3, k_i=1 (n=10)
    {
        Graph g(10);
        for (int i = 0; i < 3; ++i) {
            int a = 1 + 3*i, b = 2 + 3*i, c = 3 + 3*i;
            g.add_edge(0, a); g.add_edge(a, b); g.add_edge(b, c);
        }
        assert(exact_alpha(g) == 6);
        assert(solver.exact_fs(g) == 4);
    }

    std::cout << "All sanity assertions passed!\n";

    // Benchmark on random connected graphs n=16, 18, 20
    std::mt19937 rng(42);
    for (int n : {16, 18, 20}) {
        auto t0 = std::chrono::steady_clock::now();
        int trials = (n == 20 ? 10 : (n == 18 ? 50 : 200));
        int sum_fs = 0;
        for (int t = 0; t < trials; ++t) {
            Graph g(n);
            for (int i = 1; i < n; ++i) g.add_edge(i, rng() % i);
            int extra = rng() % (n * 2);
            for (int e = 0; e < extra; ++e) {
                int u = rng() % n, v = rng() % n;
                if (u != v) g.add_edge(u, v);
            }
            sum_fs += solver.exact_fs(g);
        }
        auto t1 = std::chrono::steady_clock::now();
        double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
        std::cout << "n=" << n << ": " << trials << " graphs in " << ms << " ms ("
                  << (ms / trials) << " ms/graph), sum_fs=" << sum_fs << "\n";
    }
    return 0;
}
