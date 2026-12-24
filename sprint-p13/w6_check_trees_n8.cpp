#include "fs_solver.hpp"
#include <iostream>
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
    const int n = 8;
    long long total = 1;
    for (int i = 0; i < n - 2; ++i) total *= n; // 262144
    int min_diff = 100;
    long long neg1_cnt = 0, fail_cnt = 0;
    for (long long code = 0; code < total; ++code) {
        int prufer[6], deg[8];
        for (int i = 0; i < 8; ++i) deg[i] = 1;
        long long tmp = code;
        for (int i = 0; i < 6; ++i) {
            prufer[i] = (int)(tmp % n);
            tmp /= n;
            deg[prufer[i]]++;
        }
        Graph g(n);
        for (int i = 0; i < 6; ++i) {
            int x = prufer[i];
            for (int v = 0; v < n; ++v) {
                if (deg[v] == 1) {
                    g.add_edge(v, x);
                    deg[v]--; deg[x]--;
                    break;
                }
            }
        }
        int u = -1, v = -1;
        for (int i = 0; i < n; ++i) if (deg[i] == 1) { if (u == -1) u = i; else v = i; }
        g.add_edge(u, v);

        int a = exact_alpha(g);
        for (int x = 0; x < n; ++x) {
            for (int y = x + 1; y < n; ++y) {
                int fs2 = exact_fs_two(solver, g, x, y);
                int diff = 2 * fs2 - a;
                if (diff < min_diff) min_diff = diff;
                if (diff == -1) neg1_cnt++;
                if (diff < -1) {
                    fail_cnt++;
                    if (fail_cnt <= 5) {
                        std::cout << "FAIL n=8 diff=" << diff << " xy=" << x << "," << y << " edges: ";
                        print_edges(g); std::cout << "\n";
                    }
                }
            }
        }
    }
    std::cout << "Exhaustive labeled trees n=8 (" << total << " trees): min(2*Fs({x,y})-alpha)="
              << min_diff << " neg1_cnt=" << neg1_cnt << " fail_cnt=" << fail_cnt << "\n";
    return 0;
}
