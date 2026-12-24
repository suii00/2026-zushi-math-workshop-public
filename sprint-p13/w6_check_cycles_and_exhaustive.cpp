#include "fs_solver.hpp"
#include <iostream>
#include <vector>

// Check (H1) on C_m
void check_cycle_h1(FsSolver& solver, int m) {
    Graph g(m);
    for (int i = 0; i < m; ++i) g.add_edge(i, (i + 1) % m);
    int a = m / 2;
    int need = (a + 1) / 2;
    // Construct canonical MIS I = {0, 2, ..., 2*a - 2}
    uint32_t I_mask = 0;
    for (int i = 0; i < a; ++i) I_mask |= (1u << (2 * i));

    uint32_t adj32[32];
    for (int i = 0; i < m; ++i) adj32[i] = static_cast<uint32_t>(g.adj[i]);
    const uint32_t full = (1u << m) - 1;

    std::cout << "C_" << m << " (alpha=" << a << ", need=" << need << "): ";
    int worst = m;
    for (int i = 0; i < a; ++i) {
        int h = 2 * i;
        // BFS from hole h, find max |S| with S <= I_mask
        solver.ensure_size(m);
        size_t words = (size_t{1} << m) / 64;
        if (words == 0) words = 1;
        std::memset(solver.vis.data(), 0, words * sizeof(uint64_t));
        uint32_t s0 = full ^ (1u << h);
        solver.vis[s0 >> 6] |= (1ull << (s0 & 63));
        solver.cur_layer.clear();
        solver.cur_layer.push_back(s0);
        int best_in_I = 0;
        for (int k = m - 1; k >= 1; --k) {
            solver.next_layer.clear();
            for (uint32_t s : solver.cur_layer) {
                if ((s & ~I_mask) == 0) {
                    best_in_I = std::max(best_in_I, k);
                    goto done_h;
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
    done_h:
        worst = std::min(worst, best_in_I);
        std::cout << "h=" << h << "->" << best_in_I << " ";
    }
    std::cout << " | min=" << worst << " (" << (worst >= need ? "PASS" : "FAIL") << ")\n";
}

// Check if g is cactus (every edge belongs to at most one simple cycle)
bool is_cactus(const Graph& g) {
    if (!g.is_connected()) return false;
    // Wait: a connected graph is cactus iff every block is K2 or C_m,
    // which holds iff every vertex in every block of size >= 3 has deg 2 inside that block.
    // Let's find blocks via Tarjan's biconnected components!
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
                if (tin[v] < tin[u]) {
                    low[u] = std::min(low[u], tin[v]);
                    st.emplace_back(u, v);
                }
            } else {
                st.emplace_back(u, v);
                self(self, v, u);
                if (!ok) return;
                low[u] = std::min(low[u], low[v]);
                if (low[v] >= tin[u]) {
                    std::vector<std::pair<int,int>> edges;
                    std::vector<int> verts;
                    while (true) {
                        auto e = st.back(); st.pop_back();
                        edges.push_back(e);
                        verts.push_back(e.first);
                        verts.push_back(e.second);
                        if ((e.first == u && e.second == v) || (e.first == v && e.second == u)) break;
                    }
                    std::sort(verts.begin(), verts.end());
                    verts.erase(std::unique(verts.begin(), verts.end()), verts.end());
                    if (verts.size() >= 3 && edges.size() != verts.size()) {
                        ok = false;
                        return;
                    }
                }
            }
        }
    };
    dfs(dfs, 0, -1);
    return ok;
}

int main() {
    FsSolver solver;
    std::cout << "=== Cycle (H1) Check (m=4..20) ===\n";
    for (int m = 4; m <= 20; ++m) check_cycle_h1(solver, m);

    std::cout << "\n=== Exhaustive Cactus & Unicyclic Check (n=3..8) ===\n";
    for (int n = 3; n <= 8; ++n) {
        std::vector<std::pair<int,int>> pairs;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v) pairs.emplace_back(u, v);
        int M = (int)pairs.size();
        long long cnt_uni = 0, cnt_cac = 0;
        long long fail_regs = 0, fail_star = 0, fail_p2_non_c4 = 0, fail_p3 = 0, fail_l1 = 0, fail_d2 = 0, fail_d3 = 0;

        for (uint32_t mask = 0; mask < (1u << M); ++mask) {
            int ec = std::popcount(mask);
            if (ec < n - 1) continue;
            // For cactus, ec <= n + (n-1)/2
            if (ec > n + (n - 1) / 2) continue;
            Graph g(n);
            for (int i = 0; i < M; ++i)
                if ((mask >> i) & 1) g.add_edge(pairs[i].first, pairs[i].second);
            if (!is_cactus(g)) continue;
            cnt_cac++;
            if (ec == n) cnt_uni++;
            int a = exact_alpha(g);
            int fsh[10];
            int best = 0;
            for (int r = 0; r < n; ++r) {
                fsh[r] = solver.exact_fs_hole(g, r);
                best = std::max(best, fsh[r]);
                if (2 * fsh[r] < a - 1) fail_p3++;
            }
            if (best < (a + 1) / 2) fail_regs++;
            bool is_c4 = (n == 4 && ec == 4);
            for (int r = 0; r < n; ++r) {
                bool ok_p2 = false;
                for (int w = 0; w < n; ++w)
                    if (g.has_edge(r, w) && fsh[r] + fsh[w] >= a + 1) { ok_p2 = true; break; }
                if (!ok_p2 && !is_c4) {
                    fail_p2_non_c4++;
                    if (fail_p2_non_c4 <= 5) {
                        std::cout << "FAIL P2 non-C4 n=" << n << " a=" << a << " r=" << r << " edges: ";
                        print_edges(g); std::cout << "\n";
                    }
                }
            }
            for (auto [u, v] : pairs) {
                if (!g.has_edge(u, v)) continue;
                if (fsh[u] + fsh[v] < a) fail_star++;
            }
            for (int r = 0; r < n; ++r) {
                Graph gm(n - 1);
                for (int u = 0; u < n; ++u) if (u != r)
                    for (int v = u + 1; v < n; ++v) if (v != r && g.has_edge(u, v))
                        gm.add_edge(u - (u > r), v - (v > r));
                if (a == exact_alpha(gm) + 1 && fsh[r] < (a + 1) / 2) fail_l1++;
            }
        }
        std::cout << "n=" << n << ": cactus=" << cnt_cac << " (unicyclic=" << cnt_uni << ") | "
                  << "regs=" << fail_regs << " star=" << fail_star << " p2(non-C4)=" << fail_p2_non_c4
                  << " p3=" << fail_p3 << " l1=" << fail_l1 << "\n";
    }
    return 0;
}
