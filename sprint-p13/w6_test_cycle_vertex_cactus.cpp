#include "fs_solver.hpp"
#include <iostream>
#include <random>
#include <vector>

// Find all vertices belonging to at least one cycle (i.e. inside a 2-connected block of size >= 3)
uint32_t cycle_vertices(const Graph& g) {
    int n = g.n;
    std::vector<int> tin(n, -1), low(n, -1);
    std::vector<std::pair<int,int>> st;
    int timer = 0;
    uint32_t cyc = 0;
    auto dfs = [&](auto&& self, int u, int p) -> void {
        tin[u] = low[u] = timer++;
        uint64_t m = g.adj[u];
        while (m) {
            int v = std::countr_zero(m); m &= m - 1;
            if (v == p) continue;
            if (tin[v] != -1) {
                if (tin[v] < tin[u]) {
                    low[u] = std::min(low[u], tin[v]);
                    st.emplace_back(u, v);
                }
            } else {
                st.emplace_back(u, v);
                self(self, v, u);
                low[u] = std::min(low[u], low[v]);
                if (low[v] >= tin[u]) {
                    std::vector<int> verts;
                    int ec = 0;
                    while (true) {
                        auto e = st.back(); st.pop_back();
                        ec++;
                        verts.push_back(e.first);
                        verts.push_back(e.second);
                        if ((e.first == u && e.second == v) || (e.first == v && e.second == u)) break;
                    }
                    std::sort(verts.begin(), verts.end());
                    verts.erase(std::unique(verts.begin(), verts.end()), verts.end());
                    if (verts.size() >= 3) {
                        for (int x : verts) cyc |= (1u << x);
                    }
                }
            }
        }
    };
    dfs(dfs, 0, -1);
    return cyc;
}

bool is_cactus(const Graph& g) {
    if (!g.is_connected()) return false;
    int n = g.n;
    std::vector<int> tin(n, -1), low(n, -1);
    std::vector<std::pair<int,int>> st;
    int timer = 0;
    bool ok = true;
    auto dfs = [&](auto&& self, int u, int p) -> void {
        tin[u] = low[u] = timer++;
        uint64_t m = g.adj[u];
        while (m) {
            int v = std::countr_zero(m); m &= m - 1;
            if (v == p) continue;
            if (tin[v] != -1) {
                if (tin[v] < tin[u]) { low[u] = std::min(low[u], tin[v]); st.emplace_back(u, v); }
            } else {
                st.emplace_back(u, v);
                self(self, v, u);
                if (!ok) return;
                low[u] = std::min(low[u], low[v]);
                if (low[v] >= tin[u]) {
                    std::vector<int> verts;
                    int ec = 0;
                    while (true) {
                        auto e = st.back(); st.pop_back();
                        ec++;
                        verts.push_back(e.first); verts.push_back(e.second);
                        if ((e.first == u && e.second == v) || (e.first == v && e.second == u)) break;
                    }
                    std::sort(verts.begin(), verts.end());
                    verts.erase(std::unique(verts.begin(), verts.end()), verts.end());
                    if (verts.size() >= 3 && ec != (int)verts.size()) { ok = false; return; }
                }
            }
        }
    };
    dfs(dfs, 0, -1);
    return ok;
}

int main() {
    FsSolver solver;
    long long fail_cac_exh = 0;
    for (int n = 3; n <= 7; ++n) {
        std::vector<std::pair<int,int>> pairs;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v) pairs.emplace_back(u, v);
        int M = (int)pairs.size();
        for (uint32_t mask = 0; mask < (1u << M); ++mask) {
            int ec = std::popcount(mask);
            if (ec < n || ec > n + (n - 1) / 2) continue;
            Graph g(n);
            for (int i = 0; i < M; ++i)
                if ((mask >> i) & 1) g.add_edge(pairs[i].first, pairs[i].second);
            if (!is_cactus(g)) continue;
            int a = exact_alpha(g);
            uint32_t cyc = cycle_vertices(g);
            for (int v = 0; v < n; ++v) {
                if ((cyc >> v) & 1) {
                    int fs = solver.exact_fs_hole(g, v);
                    if (2 * fs < a) {
                        fail_cac_exh++;
                        if (fail_cac_exh <= 5) {
                            std::cout << "FAIL cactus cycle vertex n=" << n << " a=" << a << " v=" << v << " fs=" << fs << " edges: ";
                            print_edges(g); std::cout << "\n";
                        }
                    }
                }
            }
        }
    }
    std::cout << "Exhaustive cactus n=3..7 cycle-vertex fail(< a/2) = " << fail_cac_exh << "\n";

    std::mt19937 rng(7777);
    long long fail_cac_rand = 0;
    for (int n = 8; n <= 15; ++n) {
        int trials = (n <= 12) ? 1000 : 300;
        for (int t = 0; t < trials; ++t) {
            Graph c(n);
            int cur = 1;
            while (cur < n) {
                int rem = n - cur;
                int att = std::uniform_int_distribution<int>(0, cur - 1)(rng);
                if (rem >= 2 && rng() % 3 != 0) {
                    int k = std::uniform_int_distribution<int>(2, std::min(rem, 5))(rng);
                    int prev = att;
                    for (int i = 0; i < k; ++i) { c.add_edge(prev, cur); prev = cur++; }
                    c.add_edge(prev, att);
                } else {
                    c.add_edge(att, cur++);
                }
            }
            int a = exact_alpha(c);
            uint32_t cyc = cycle_vertices(c);
            for (int v = 0; v < n; ++v) {
                if ((cyc >> v) & 1) {
                    int fs = solver.exact_fs_hole(c, v);
                    if (2 * fs < a) {
                        fail_cac_rand++;
                        if (fail_cac_rand <= 5) {
                            std::cout << "FAIL rand cactus cycle vertex n=" << n << " a=" << a << " v=" << v << " fs=" << fs << " edges: ";
                            print_edges(c); std::cout << "\n";
                        }
                    }
                }
            }
        }
    }
    std::cout << "Random cactus n=8..15 cycle-vertex fail(< a/2) = " << fail_cac_rand << "\n";
    return 0;
}
