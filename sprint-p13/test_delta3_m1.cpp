#include "fs_solver.hpp"
#include <iostream>
#include <random>
#include <vector>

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
    // 1. Exhaustive n=6, 7 2-conn delta>=3 (all MIS |I|>=2, all h in I)
    long long tot_g = 0, tot_mis = 0, below_m1 = 0, fail_ceil = 0;
    for (int n : {5, 6, 7}) {
        std::vector<std::pair<int,int>> pairs;
        for (int u=0; u<n; ++u) for (int v=u+1; v<n; ++v) pairs.emplace_back(u,v);
        int M = pairs.size();
        for (uint32_t mask = 0; mask < (1u << M); ++mask) {
            if (std::popcount(mask) < (3*n + 1)/2) continue;
            Graph g(n);
            for (int i=0; i<M; ++i) if ((mask>>i)&1) g.add_edge(pairs[i].first, pairs[i].second);
            bool d3 = true;
            for (int u=0; u<n; ++u) if (std::popcount(g.adj[u]) < 3) { d3=false; break; }
            if (!d3 || !is_2connected(g)) continue;
            tot_g++;
            uint32_t N = 1u << n;
            for (uint32_t s=1; s<N; ++s) {
                int sz = std::popcount(s);
                if (sz < 2 || !is_independent_mask(s, g.adj)) continue;
                bool maxl = true;
                for (int u=0; u<n; ++u) if (!((s>>u)&1) && (g.adj[u]&s)==0) { maxl=false; break; }
                if (!maxl) continue;
                tot_mis++;
                int wh = -1;
                int w = worst_h_rf_in_I(g, s, &wh);
                if (w < sz - 1) {
                    below_m1++;
                    if (below_m1 <= 5) {
                        std::cout << "[n=" << n << " BELOW |I|-1] |I|=" << sz << " w=" << w << " h=" << wh << "\n";
                    }
                }
                if (w < (sz + 1) / 2) fail_ceil++;
            }
        }
    }
    std::cout << "Exhaustive n<=7 2-conn delta>=3: graphs=" << tot_g << " MIS=" << tot_mis
              << " below_|I|-1=" << below_m1 << " fail_ceil=" << fail_ceil << "\n";

    // 2. Test cubic diamond ring k=3 (n=12) and k=4 (n=16) for h in I!
    for (int k : {3, 4}) {
        int n = 4 * k;
        Graph g(n);
        for (int i=0; i<k; ++i) {
            int a = 2*i, b = 2*i + 1, nxt = (2*i + 2) % (2*k);
            int c = 2*k + 2*i, d = 2*k + 2*i + 1;
            g.add_edge(a,c); g.add_edge(a,d); g.add_edge(b,c); g.add_edge(b,d); g.add_edge(c,d); g.add_edge(b,nxt);
        }
        uint32_t N = 1u << n;
        int min_diff = 99, fails = 0, mis_cnt = 0;
        for (uint32_t s=1; s<N; ++s) {
            int sz = std::popcount(s);
            if (sz < 2 || !is_independent_mask(s, g.adj)) continue;
            bool maxl = true;
            for (int u=0; u<n; ++u) if (!((s>>u)&1) && (g.adj[u]&s)==0) { maxl=false; break; }
            if (!maxl) continue;
            mis_cnt++;
            if (n == 16 && mis_cnt > 20) break; // keep fast
            int w = worst_h_rf_in_I(g, s);
            min_diff = std::min(min_diff, w - (sz - 1));
            if (w < (sz + 1) / 2) fails++;
        }
        std::cout << "Diamond ring k=" << k << " (n=" << n << "): checked_MIS=" << mis_cnt
                  << " min(w-(|I|-1))=" << min_diff << " fail_ceil=" << fails << "\n";
    }

    // 3. Test 2-conn delta>=3 bipartite graphs (k=3-regular / near-3-regular) n=10..14
    std::mt19937 rng(123456);
    int b_tot = 0, b_below = 0, b_fail = 0;
    for (int trial = 0; trial < 300; ++trial) {
        int r = 4 + (trial % 4); // 4..7
        int n = 2 * r;
        Graph g(n);
        for (int i=0; i<r; ++i) {
            g.add_edge(i, r + i);
            g.add_edge(i, r + (i+1)%r);
            g.add_edge(i, r + (i+2)%r);
        }
        // Random swaps
        for (int s=0; s<2*r; ++s) {
            int u1=rng()%r, v1=r+rng()%r, u2=rng()%r, v2=r+rng()%r;
            if (u1!=u2 && v1!=v2 && g.has_edge(u1,v1) && g.has_edge(u2,v2) && !g.has_edge(u1,v2) && !g.has_edge(u2,v1)) {
                g.remove_edge(u1,v1); g.remove_edge(u2,v2);
                g.add_edge(u1,v2); g.add_edge(u2,v1);
            }
        }
        if (!is_2connected(g)) continue;
        b_tot++;
        uint32_t I_mask = ((1u << r) - 1) << r;
        int w = worst_h_rf_in_I(g, I_mask);
        if (w < r - 1) b_below++;
        if (w < (r + 1)/2) b_fail++;
    }
    std::cout << "Cubic 2-conn bip n=8..14: tot=" << b_tot << " below_|I|-1=" << b_below << " fail_ceil=" << b_fail << "\n";
    return 0;
}
