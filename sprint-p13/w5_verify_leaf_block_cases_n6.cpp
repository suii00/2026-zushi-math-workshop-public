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

std::vector<uint32_t> components_minus(const Graph& g, uint32_t mask, int r) {
    uint32_t rem = mask & ~(1u << r);
    uint32_t vis = 0;
    std::vector<uint32_t> comps;
    for (int v = 0; v < g.n; ++v) {
        if (!((rem >> v) & 1) || ((vis >> v) & 1)) continue;
        uint32_t comp = 0, q = 1u << v;
        vis |= q;
        while (q) {
            int u = std::countr_zero(q); q &= q - 1;
            comp |= (1u << u);
            uint32_t nxt = (uint32_t)g.adj[u] & rem & ~vis;
            vis |= nxt; q |= nxt;
        }
        comps.push_back(comp);
    }
    return comps;
}

Graph induced_sub(const Graph& g, uint32_t mask, std::vector<int>* verts_out = nullptr) {
    std::vector<int> vs;
    for (int i = 0; i < g.n; ++i) if ((mask >> i) & 1) vs.push_back(i);
    Graph sub((int)vs.size());
    for (int i = 0; i < (int)vs.size(); ++i)
        for (int j = i + 1; j < (int)vs.size(); ++j)
            if (g.has_edge(vs[i], vs[j])) sub.add_edge(i, j);
    if (verts_out) *verts_out = vs;
    return sub;
}

int main() {
    FsSolver solver;
    long long caseA = 0, caseB1 = 0, caseB2_even = 0, caseB2_odd = 0;
    long long failA = 0, failB1 = 0, failB2_even = 0, failB2_odd = 0;

    for (int n = 4; n <= 6; ++n) {
        std::vector<std::pair<int,int>> pairs;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                pairs.emplace_back(u, v);
        int M = (int)pairs.size();
        for (uint32_t mask = 0; mask < (1u << M); ++mask) {
            int m = std::popcount(mask);
            if (m <= n - 1) continue; // skip trees
            Graph g(n);
            for (int i = 0; i < M; ++i)
                if ((mask >> i) & 1) g.add_edge(pairs[i].first, pairs[i].second);
            if (!g.is_connected() || is_2connected(g)) continue;

            // Find a leaf block: a cut-vertex r and a component B' of G - r such that B = B' + r is 2-conn or K2
            bool found_leaf_block = false;
            for (int r = 0; r < n && !found_leaf_block; ++r) {
                auto comps = components_minus(g, (1u << n) - 1, r);
                if (comps.size() < 2) continue;
                for (uint32_t bp_mask : comps) {
                    uint32_t b_mask = bp_mask | (1u << r);
                    Graph B = induced_sub(g, b_mask);
                    bool b_is_leaf_block = (B.n == 2) || is_2connected(B);
                    if (!b_is_leaf_block) continue;
                    found_leaf_block = true;
                    uint32_t h_mask = (((1u << n) - 1) ^ bp_mask);
                    Graph H = induced_sub(g, h_mask);
                    Graph Bp = induced_sub(g, bp_mask);
                    Graph Hp = induced_sub(g, h_mask ^ (1u << r));
                    int ag = exact_alpha(g);
                    int ab = exact_alpha(B), abp = exact_alpha(Bp);
                    int ah = exact_alpha(H), ahp = exact_alpha(Hp);
                    int fs_g = solver.exact_fs(g);
                    int fs_r = solver.exact_fs_hole(g, r);
                    int req = (ag + 1) / 2;

                    if (ab == abp + 1 && ah == ahp + 1) {
                        caseA++;
                        if (ag != abp + ahp + 1 || fs_r < req) failA++;
                    } else if (B.n == 2) {
                        caseB1++;
                        if (ag != abp + ahp || fs_g < req) failB1++;
                    } else {
                        auto hcomps = components_minus(g, h_mask, r);
                        int tH = 0;
                        for (uint32_t c : hcomps) if (std::popcount(c) >= 2) tH++;
                        if (tH % 2 == 0) {
                            caseB2_even++;
                            if (ag != abp + ahp || fs_g < req) failB2_even++;
                        } else {
                            caseB2_odd++;
                            if (ag != abp + ahp || fs_r < req) failB2_odd++;
                        }
                    }
                    break;
                }
            }
            if (!found_leaf_block) {
                std::cout << "ERROR: no leaf block found!\n";
                return 1;
            }
        }
    }
    std::cout << "Non-tree, non-2-conn connected graphs n=4..6 leaf-block audit:\n"
              << "  Case A:      " << caseA << " fail=" << failA << "\n"
              << "  Case B1(K2): " << caseB1 << " fail=" << failB1 << "\n"
              << "  Case B2(ev): " << caseB2_even << " fail=" << failB2_even << "\n"
              << "  Case B2(od): " << caseB2_odd << " fail=" << failB2_odd << "\n";
    return 0;
}
