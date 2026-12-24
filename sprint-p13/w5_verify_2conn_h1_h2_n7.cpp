#include "fs_solver.hpp"
#include <chrono>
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
    auto t0 = std::chrono::steady_clock::now();
    long long tot_2c = 0, h1_triples = 0, h1_fail = 0, h2_cases = 0, h2_fail = 0;
    std::vector<uint32_t> mis_list;
    std::vector<uint32_t> reach(128, 0), good(128, 0), cur, nxt, indep_states;

    for (int n = 3; n <= 7; ++n) {
        const uint32_t N = 1u << n;
        const uint32_t full = N - 1;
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
            tot_2c++;
            int ab = exact_alpha(g);
            if (ab < 2) continue;

            uint32_t adj32[8] = {};
            for (int i = 0; i < n; ++i) adj32[i] = (uint32_t)g.adj[i];
            auto is_indep = [&](uint32_t s) {
                uint32_t m = s;
                while (m) { int x = std::countr_zero(m); m &= m - 1; if (adj32[x] & s) return false; }
                return true;
            };

            mis_list.clear();
            for (uint32_t s = 0; s < N; ++s)
                if (std::popcount(s) == ab && is_indep(s)) mis_list.push_back(s);

            std::fill(reach.begin(), reach.begin() + N, 0);
            indep_states.clear();
            cur.clear();
            for (int h = 0; h < n; ++h) {
                uint32_t s = full ^ (1u << h);
                reach[s] |= (1u << h);
                cur.push_back(s);
                if (is_indep(s)) indep_states.push_back(s);
            }
            for (int k = n - 1; k >= 2; --k) {
                nxt.clear();
                for (uint32_t s : cur) {
                    uint32_t r = reach[s], pegs = s, holes = full ^ s;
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
                                if (reach[ns] == 0) {
                                    if (is_indep(ns)) indep_states.push_back(ns);
                                    else nxt.push_back(ns);
                                }
                                reach[ns] |= r;
                            }
                        }
                    }
                }
                cur.swap(nxt);
                if (cur.empty()) break;
            }

            // Check (H1): for every MIS I and every h in I, exists S <= I reachable from h with |S| >= ceil(ab/2)
            int req1 = (ab + 1) / 2;
            std::fill(good.begin(), good.begin() + N, 0);
            for (uint32_t s : indep_states)
                if (std::popcount(s) >= req1) good[s] = reach[s];
            for (int i = 0; i < n; ++i)
                for (uint32_t m = 0; m < N; ++m)
                    if (m & (1u << i)) good[m] |= good[m ^ (1u << i)];
            for (uint32_t I : mis_list) {
                h1_triples += ab;
                if ((I & ~good[I]) != 0) h1_fail++;
            }

            // Check (H2): for every r with alpha(B) == alpha(B-r)+1, exists MIS I (r in I) and S <= I\r reachable from r with |S| >= ceil((ab-1)/2)
            int req2 = ab / 2; // ceil((ab-1)/2) = ab/2
            std::fill(good.begin(), good.begin() + N, 0);
            for (uint32_t s : indep_states)
                if (std::popcount(s) >= req2) good[s] = reach[s];
            for (int i = 0; i < n; ++i)
                for (uint32_t m = 0; m < N; ++m)
                    if (m & (1u << i)) good[m] |= good[m ^ (1u << i)];
            for (int r = 0; r < n; ++r) {
                Graph bm(n - 1);
                for (int u = 0; u < n; ++u) if (u != r)
                    for (int v = u + 1; v < n; ++v) if (v != r && g.has_edge(u, v))
                        bm.add_edge(u - (u > r), v - (v > r));
                if (exact_alpha(bm) + 1 == ab) {
                    h2_cases++;
                    bool ok = false;
                    for (uint32_t I : mis_list) {
                        uint32_t I_no_r = I & ~(1u << r);
                        if ((good[I_no_r] >> r) & 1u) { ok = true; break; }
                    }
                    if (!ok) h2_fail++;
                }
            }
        }
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "Exhaustive 2-connected n=3..7 (" << tot_2c << " graphs, " << sec << "s):\n"
              << "  (H1) triples (B,I,h)=" << h1_triples << " h1_fail=" << h1_fail << "\n"
              << "  (H2) boundary pairs (B,r)=" << h2_cases << " h2_fail=" << h2_fail << "\n";
    return 0;
}
