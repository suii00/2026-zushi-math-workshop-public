#include "fs_solver.hpp"
#include <iostream>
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

// Check if V \ {h} can be reverse-filled from SOME subset of I of size >= |I|-1
// using ONLY:
// - Reverse IH: x -> (y, x') with x, x' in I, y in H
// - Reverse HH: y -> (y', y'') or x -> (y, y') (actually just exact BFS restricted to |pegs in I| >= |I|-1? No, check |I|-1!)
// Wait: let's test pure "single hole in I" (Reverse IH only) vs "allowing H-edges (Reverse HH + IH, zero Reverse HI)"!
bool can_fill_no_HI(const Graph& g, uint32_t I_mask, int h) {
    int n = g.n;
    uint32_t N = 1u << n, full = N - 1, s0 = full ^ (1u << h);
    int isz = std::popcount(I_mask);
    std::vector<uint8_t> vis(N, 0);
    vis[s0] = 1;
    std::vector<uint32_t> cur = {s0}, nxt;
    while (!cur.empty()) {
        nxt.clear();
        for (uint32_t s : cur) {
            // In forward view: only allow moves that keep (s & I_mask) == I_mask or |s & I_mask| == |I|-1?
            // Wait: in reverse view, NO Reverse HI means in forward view NO forward IH (y <- (x, y') where y in H, x in I, y' in H)!
            // Actually just check: can forward moves avoid decreasing |s & I_mask| below |I|-1?
            // Wait: a forward move x - y -> z:
            //   - IH move: x in I, y in H, z in I: |I_pegs| stays same! (Reverse: z -> (y, x) is Reverse IH!)
            //   - HI move: x in H, y in I, z in H: removes y in I, adds z in H! (Reverse: z -> (y, x) is Reverse HI!)
            //   - HH moves: (x in I, y in H, z in H) removes x in I, y in H, adds z in H? NO, Reverse of that is z(H) -> (y(H), x(I)) which IS Reverse HI!
            // Wait: forward (y'(H) - y(H) -> x(I)) gives Reverse x(I) -> (y(H), y'(H))!
            uint32_t holes = full ^ s;
            for (int y = 0; y < n; ++y) if ((s >> y) & 1) {
                uint32_t xm = (uint32_t)g.adj[y] & s;
                uint32_t zm = (uint32_t)g.adj[y] & holes;
                while (xm) {
                    int x = std::countr_zero(xm); xm &= xm - 1;
                    uint32_t zm2 = zm;
                    while (zm2) {
                        int z = std::countr_zero(zm2); zm2 &= zm2 - 1;
                        // Forward move x - y -> z.
                        // Reverse move: z -> (y, x).
                        // Allow ONLY if Reverse move is NOT Reverse HI (i.e. NOT (z in H and (x in I or y in I))):
                        bool z_in_H = !((I_mask >> z) & 1);
                        bool x_in_I = (I_mask >> x) & 1;
                        bool y_in_I = (I_mask >> y) & 1;
                        if (z_in_H && (x_in_I || y_in_I)) continue; // forbid Reverse HI!
                        uint32_t ns = s ^ (1u<<x) ^ (1u<<y) ^ (1u<<z);
                        if (!vis[ns]) {
                            vis[ns] = 1;
                            if ((ns & ~I_mask) == 0 && std::popcount(ns) >= isz - 1) return true;
                            nxt.push_back(ns);
                        }
                    }
                }
            }
        }
        cur.swap(nxt);
    }
    return false;
}

int main() {
    int tot = 0, mis_cnt = 0, fail_no_hi = 0;
    for (int n : {5, 6, 7}) {
        std::vector<std::pair<int,int>> pairs;
        for (int u=0; u<n; ++u) for (int v=u+1; v<n; ++v) pairs.emplace_back(u,v);
        int M = pairs.size();
        for (uint32_t mask = 0; mask < (1u << M); ++mask) {
            if (std::popcount(mask) < (3*n + 1)/2) continue;
            Graph g(n);
            for (int i=0;i<M;++i) if ((mask>>i)&1) g.add_edge(pairs[i].first, pairs[i].second);
            bool d3 = true;
            for (int u=0;u<n;++u) if (std::popcount(g.adj[u])<3) { d3=false; break; }
            if (!d3 || !is_2connected(g)) continue;
            tot++;
            uint32_t N = 1u << n;
            for (uint32_t s=1; s<N; ++s) {
                int sz = std::popcount(s);
                if (sz < 3 || !is_independent_mask(s, g.adj)) continue;
                bool maxl = true;
                for (int u=0; u<n; ++u) if (!((s>>u)&1) && (g.adj[u]&s)==0) { maxl=false; break; }
                if (!maxl) continue;
                mis_cnt++;
                for (int h=0; h<n; ++h) if ((s>>h)&1) {
                    if (!can_fill_no_HI(g, s, h)) {
                        fail_no_hi++;
                        if (fail_no_hi <= 5) {
                            std::cout << "[NO-HI FAIL] n=" << n << " |I|=" << sz << " h=" << h << "\n";
                        }
                        break;
                    }
                }
            }
        }
    }
    std::cout << "n<=7 2-conn delta>=3: graphs=" << tot << " MIS=" << mis_cnt << " fail_no_HI=" << fail_no_hi << "\n";
    return 0;
}
