#include "fs_solver.hpp"
#include <iostream>
#include <set>
#include <vector>

// Generate all non-crossing chord sets on cycle 0..n-1
void gen_outerplanar(int n, std::vector<Graph>& out) {
    // All chords (u, v) with 0 <= u < v < n, v - u >= 2, and (u,v) != (0, n-1)
    std::vector<std::pair<int,int>> chords;
    for (int u = 0; u < n; ++u) {
        for (int v = u + 2; v < n; ++v) {
            if (u == 0 && v == n - 1) continue;
            chords.emplace_back(u, v);
        }
    }
    int C = (int)chords.size();
    std::vector<uint64_t> conflict(C, 0);
    for (int i = 0; i < C; ++i) {
        auto [a, b] = chords[i];
        for (int j = 0; j < C; ++j) {
            if (i == j) continue;
            auto [c, d] = chords[j];
            // crossing iff a < c < b < d or c < a < d < b
            if ((a < c && c < b && b < d) || (c < a && a < d && d < b)) {
                conflict[i] |= (1ull << j);
            }
        }
    }
    Graph base(n);
    for (int i = 0; i < n; ++i) base.add_edge(i, (i + 1) % n);

    std::vector<int> chosen;
    auto dfs = [&](auto&& self, int idx, uint64_t forbidden) -> void {
        if (idx == C) {
            Graph g = base;
            for (int k : chosen) g.add_edge(chords[k].first, chords[k].second);
            out.push_back(std::move(g));
            return;
        }
        self(self, idx + 1, forbidden);
        if (!((forbidden >> idx) & 1)) {
            chosen.push_back(idx);
            self(self, idx + 1, forbidden | conflict[idx]);
            chosen.pop_back();
        }
    };
    dfs(dfs, 0, 0);
}

// Enumerate all MISs of g
void get_all_mis(const Graph& g, int alpha, std::vector<uint32_t>& out) {
    const int n = g.n;
    const uint32_t all = (1u << n) - 1;
    uint32_t adj32[32];
    for (int i = 0; i < n; ++i) adj32[i] = (uint32_t)g.adj[i];

    auto dfs = [&](auto&& self, uint32_t cand, uint32_t cur, int sz) -> void {
        if (sz + std::popcount(cand) < alpha) return;
        if (cand == 0) {
            if (sz == alpha) out.push_back(cur);
            return;
        }
        int v = std::countr_zero(cand);
        uint32_t c2 = cand & ~(1u << v);
        // exclude v
        self(self, c2, cur, sz);
        // include v
        self(self, c2 & ~adj32[v], cur | (1u << v), sz + 1);
    };
    dfs(dfs, all, 0, 0);
}

int main() {
    FsSolver solver;
    for (int n = 3; n <= 10; ++n) {
        std::vector<Graph> gs;
        gen_outerplanar(n, gs);
        long long fail_h1 = 0, fail_h2 = 0, fail_star = 0, fail_p3 = 0, fail_p2_nonc4 = 0;
        long long h1_checks = 0, h2_checks = 0;
        for (const auto& g : gs) {
            int a = exact_alpha(g);
            int need = (a + 1) / 2;
            int fsh[16];
            for (int r = 0; r < n; ++r) {
                fsh[r] = solver.exact_fs_hole(g, r);
                if (2 * fsh[r] < a - 1) fail_p3++;
            }
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (g.has_edge(u, v) && fsh[u] + fsh[v] < a) fail_star++;
            if (!(n == 4 && g.edge_count() == 4)) {
                for (int r = 0; r < n; ++r) {
                    bool ok = false;
                    for (int w = 0; w < n; ++w)
                        if (g.has_edge(r, w) && fsh[r] + fsh[w] >= a + 1) { ok = true; break; }
                    if (!ok) fail_p2_nonc4++;
                }
            }
            std::vector<uint32_t> miss;
            get_all_mis(g, a, miss);
            solver.compute_all_reachable(g); // wait: compute_all_reachable starts from ANY h!
            // For H1 we need reachable from SPECIFIC h! Let's do per-h BFS only if a >= 2.
            if (a >= 2) {
                uint32_t adj32[32];
                for (int i = 0; i < n; ++i) adj32[i] = (uint32_t)g.adj[i];
                const uint32_t full = (1u << n) - 1;
                // For each h in [0..n-1] that lies in some MIS, run BFS from hole h once!
                uint32_t union_mis = 0;
                for (uint32_t I : miss) union_mis |= I;
                for (int h = 0; h < n; ++h) {
                    if (!((union_mis >> h) & 1)) continue;
                    // Check if all I containing h are reachable with |S| >= need
                    size_t words = (size_t{1} << n) / 64;
                    if (words == 0) words = 1;
                    std::memset(solver.vis.data(), 0, words * sizeof(uint64_t));
                    uint32_t s0 = full ^ (1u << h);
                    solver.vis[s0 >> 6] |= (1ull << (s0 & 63));
                    solver.cur_layer.clear();
                    solver.cur_layer.push_back(s0);
                    for (int k = n - 1; k >= need + 1; --k) {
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
                                            solver.next_layer.push_back(ns);
                                        }
                                    }
                                }
                            }
                        }
                        solver.cur_layer.swap(solver.next_layer);
                        if (solver.cur_layer.empty()) break;
                    }
                    // Now check every I containing h
                    for (uint32_t I : miss) {
                        if (!((I >> h) & 1)) continue;
                        h1_checks++;
                        bool ok = false;
                        // Iterate subsets S of I of size >= need
                        uint32_t sub = I;
                        while (sub) {
                            if (std::popcount(sub) >= need && solver.is_reachable(sub)) { ok = true; break; }
                            sub = (sub - 1) & I;
                        }
                        if (!ok) fail_h1++;
                    }
                    // Check H2 at r = h if alpha(g - r) == a - 1
                    Graph gm(n - 1);
                    for (int u = 0; u < n; ++u) if (u != h)
                        for (int v = u + 1; v < n; ++v) if (v != h && g.has_edge(u, v))
                            gm.add_edge(u - (u > h), v - (v > h));
                    int am = exact_alpha(gm);
                    if (am == a - 1) {
                        h2_checks++;
                        int need2 = (am + 1) / 2;
                        bool ok2 = false;
                        for (uint32_t I : miss) {
                            uint32_t Im = I & ~(1u << h);
                            uint32_t sub = Im;
                            while (sub) {
                                if (std::popcount(sub) >= need2 && solver.is_reachable(sub)) { ok2 = true; break; }
                                sub = (sub - 1) & Im;
                            }
                            if (ok2) break;
                        }
                        if (!ok2) fail_h2++;
                    }
                }
            }
        }
        std::cout << "Outerplanar n=" << n << " (" << gs.size() << " labeled): "
                  << "h1(" << h1_checks << ")=" << fail_h1 << " "
                  << "h2(" << h2_checks << ")=" << fail_h2 << " "
                  << "star=" << fail_star << " p3=" << fail_p3 << " p2(nonC4)=" << fail_p2_nonc4 << "\n";
    }
    return 0;
}
