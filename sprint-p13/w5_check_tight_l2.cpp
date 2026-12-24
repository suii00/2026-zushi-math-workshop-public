#include "fs_solver.hpp"
#include <iostream>
#include <vector>

bool is_2connected(const Graph& g) {
    const int n = g.n;
    if (n < 3) return false;
    for (int i = 0; i < n; ++i)
        if (std::popcount(g.adj[i]) < 2) return false;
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
                ch++; self(self, v, u);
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

int main() {
    FsSolver solver;
    // Check 2-conn n<=7 where alpha(B) == alpha(B-r)+1 and alpha(B-r) is even (2 or 4)
    int cnt = 0, tight_no_Nr = 0;
    for (int n = 4; n <= 7; ++n) {
        std::vector<std::pair<int,int>> pairs;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                pairs.emplace_back(u, v);
        int M = (int)pairs.size();
        for (uint32_t mask = 0; mask < (1u << M); ++mask) {
            if (std::popcount(mask) < n) continue;
            Graph g(n);
            for (int i = 0; i < M; ++i)
                if ((mask >> i) & 1) g.add_edge(pairs[i].first, pairs[i].second);
            if (!is_2connected(g)) continue;
            int ab = exact_alpha(g);
            if (ab % 2 == 0) continue; // need alpha(B-r) even => alpha(B) odd
            for (int r = 0; r < n; ++r) {
                Graph bm(n - 1);
                for (int u = 0; u < n; ++u) if (u != r)
                    for (int v = u + 1; v < n; ++v) if (v != r && g.has_edge(u, v))
                        bm.add_edge(u - (u > r), v - (v > r));
                int abm = exact_alpha(bm);
                if (ab == abm + 1) {
                    cnt++;
                    // Compute fs_no_Nr
                    uint32_t adj32[32];
                    for (int i = 0; i < n; ++i) adj32[i] = (uint32_t)g.adj[i];
                    uint32_t full = (1u << n) - 1;
                    uint32_t Nr = adj32[r] | (1u << r);
                    std::vector<uint64_t> vis((1u << n) / 64 + 1, 0);
                    uint32_t s0 = full ^ (1u << r);
                    vis[s0 >> 6] |= (1ull << (s0 & 63));
                    std::vector<uint32_t> cur = {s0}, nxt;
                    int best_no_Nr = -1, best_r = -1;
                    auto is_indep = [&](uint32_t s) {
                        uint32_t m = s;
                        while (m) { int x = std::countr_zero(m); m &= m - 1; if (adj32[x] & s) return false; }
                        return true;
                    };
                    for (int k = n - 1; k >= 2; --k) {
                        nxt.clear();
                        for (uint32_t s : cur) {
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
                                        if (!((vis[ns >> 6] >> (ns & 63)) & 1)) {
                                            vis[ns >> 6] |= (1ull << (ns & 63));
                                            if (is_indep(ns)) {
                                                best_r = std::max<int>(best_r, std::popcount(ns));
                                                if ((ns & Nr) == 0) best_no_Nr = std::max<int>(best_no_Nr, std::popcount(ns));
                                            }
                                            nxt.push_back(ns);
                                        }
                                    }
                                }
                            }
                        }
                        cur.swap(nxt);
                        if (cur.empty()) break;
                    }
                    if (best_no_Nr == abm / 2) {
                        tight_no_Nr++;
                        if (tight_no_Nr <= 5) {
                            std::cout << "[TIGHT L2 even] n=" << n << " r=" << r << " abm=" << abm
                                      << " fs_no_Nr=" << best_no_Nr << " fs_r=" << best_r << " edges: ";
                            print_edges(g); std::cout << "\n";
                        }
                    }
                }
            }
        }
    }
    std::cout << "2-conn n<=7 (alpha(B-r) even, L2): cnt=" << cnt << " tight(==abm/2)=" << tight_no_Nr << "\n";
    return 0;
}
