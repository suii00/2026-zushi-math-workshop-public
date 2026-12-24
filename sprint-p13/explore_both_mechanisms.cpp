#include "fs_solver.hpp"
#include <iostream>
#include <random>
#include <vector>
#include <numeric>
#include <algorithm>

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

int worst_h_rf_in_I(const Graph& g, uint32_t I_mask, int* out_h = nullptr) {
    int n = g.n;
    uint32_t N = 1u << n, full = N - 1;
    int worst = 99;
    std::vector<uint8_t> vis(N);
    for (int h = 0; h < n; ++h) {
        if (!((I_mask >> h) & 1)) continue;
        std::fill(vis.begin(), vis.end(), 0);
        uint32_t s0 = full ^ (1u << h);
        vis[s0] = 1;
        std::vector<uint32_t> cur = {s0}, nxt;
        while (!cur.empty()) {
            nxt.clear();
            for (uint32_t s : cur) {
                uint32_t holes = full ^ s;
                for (int y = 0; y < n; ++y) if ((s >> y) & 1) {
                    uint32_t xm = (uint32_t)g.adj[y] & s;
                    uint32_t zm = (uint32_t)g.adj[y] & holes;
                    while (xm) {
                        int x = std::countr_zero(xm); xm &= xm - 1;
                        uint32_t zm2 = zm;
                        while (zm2) {
                            int z = std::countr_zero(zm2); zm2 &= zm2 - 1;
                            uint32_t ns = s ^ (1u << x) ^ (1u << y) ^ (1u << z);
                            if (!vis[ns]) { vis[ns] = 1; nxt.push_back(ns); }
                        }
                    }
                }
            }
            cur.swap(nxt);
        }
        int best = 0;
        for (uint32_t sub = I_mask; sub > 0; sub = (sub - 1) & I_mask) {
            if (vis[sub]) best = std::max<int>(best, std::popcount(sub));
        }
        if (best < worst) { worst = best; if (out_h) *out_h = h; }
    }
    return worst;
}

int main() {
    std::mt19937 rng(20261207);

    // Part A: Test 2-conn delta >= 3 Maximal-IS RF-from-any-h-in-I on n=8..13 (random + 2-cut rings)
    int d3_tot = 0, d3_mis_tot = 0, d3_fails = 0;
    int d3_below_m1 = 0;
    double d3_min_r = 2.0;
    int d3_min_m = 99;

    for (int trial = 0; trial < 1500; ++trial) {
        int n = 8 + (trial % 6); // 8..13
        Graph g(n);
        if (trial % 3 == 0) {
            // 2-cut construction: two blocks separated by {0, 1}
            int nA = 3 + (rng() % (n - 5));
            int nB = n - 2 - nA;
            if (nB < 3) continue;
            for (int i=0;i<nA;++i) {
                g.add_edge(2+i, 2+(i+1)%nA);
                g.add_edge(2+i, i%2);
                if (rng()%2) g.add_edge(2+i, (i+1)%2);
            }
            for (int i=0;i<nB;++i) {
                int b0 = 2+nA;
                g.add_edge(b0+i, b0+(i+1)%nB);
                g.add_edge(b0+i, i%2);
                if (rng()%2) g.add_edge(b0+i, (i+1)%2);
            }
            for (int u=0;u<n;++u) {
                while (std::popcount(g.adj[u]) < 3) {
                    int v = (u < 2) ? (2 + rng()%(n-2)) : ((u < 2+nA) ? (rng()%(2+nA)) : (rng()%2 ? rng()%2 : 2+nA+rng()%nB));
                    if (v != u) g.add_edge(u, v);
                }
            }
        } else {
            // Random cubic/delta>=3
            for (int i=0;i<n;++i) g.add_edge(i, (i+1)%n);
            for (int i=0;i<n;++i) {
                int guard=0;
                while (std::popcount(g.adj[i]) < 3 && ++guard < 30) {
                    int v = rng() % n;
                    if (v != i) g.add_edge(i, v);
                }
            }
        }
        bool ok3 = true;
        for (int i=0;i<n;++i) if (std::popcount(g.adj[i]) < 3) ok3 = false;
        if (!ok3 || !is_2connected(g)) continue;
        d3_tot++;
        uint32_t N = 1u << n;
        for (uint32_t s = 1; s < N; ++s) {
            int sz = std::popcount(s);
            if (sz < 2 || !is_independent_mask(s, g.adj)) continue;
            bool maxl = true;
            for (int u=0;u<n;++u) if (!((s>>u)&1) && (g.adj[u]&s)==0) { maxl=false; break; }
            if (!maxl) continue;
            d3_mis_tot++;
            int wh = -1;
            int w = worst_h_rf_in_I(g, s, &wh);
            int marg = w - (sz + 1) / 2;
            double r = (double)w / sz;
            if (w < sz - 1) d3_below_m1++;
            if (marg < 0) {
                d3_fails++;
                std::cout << "!!! [2CONN DELTA>=3 h-in-I FAIL] n=" << n << " |I|=" << sz
                          << " h=" << wh << " worst=" << w << " edges: ";
                for (int u=0;u<n;++u) for (int v=u+1;v<n;++v) if (g.has_edge(u,v)) std::cout << u << "-" << v << " ";
                std::cout << "\n";
            }
            if (marg < d3_min_m || (marg == d3_min_m && r < d3_min_r - 1e-9)) {
                d3_min_m = marg; d3_min_r = r;
                std::cout << "[2CONN DELTA>=3 h-in-I TIGHT] n=" << n << " |I|=" << sz
                          << " h=" << wh << " worst=" << w << "/" << sz << " (marg=" << marg << ", r=" << r << ")\n";
            }
        }
    }
    std::cout << "2-conn delta>=3 h-in-I: graphs=" << d3_tot << " MIS=" << d3_mis_tot
              << " fails=" << d3_fails << " below_|I|-1=" << d3_below_m1
              << " min_m=" << d3_min_m << " min_r=" << d3_min_r << "\n";
    return 0;
}
