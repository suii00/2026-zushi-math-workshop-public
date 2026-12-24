#include "fs_solver.hpp"
#include <algorithm>
#include <iostream>
#include <map>
#include <random>
#include <string>
#include <vector>

using AdjList = std::vector<std::vector<int>>;

std::string rooted_shape(const AdjList& tree, int v, int p) {
    std::vector<std::string> sub;
    for (int u : tree[v]) if (u != p) sub.push_back(rooted_shape(tree, u, v));
    std::sort(sub.begin(), sub.end());
    std::string res = "(";
    for (const auto& s : sub) res += s;
    return res + ")";
}

std::vector<AdjList> next_trees(const std::vector<AdjList>& trees) {
    std::map<std::string, AdjList> uniq;
    for (const auto& t : trees) {
        int leaf = static_cast<int>(t.size());
        for (int p = 0; p < leaf; ++p) {
            AdjList nt = t;
            nt[p].push_back(leaf);
            nt.push_back({p});
            std::string shape = rooted_shape(nt, 0, -1);
            for (int r = 1; r <= leaf; ++r) shape = std::min(shape, rooted_shape(nt, r, -1));
            uniq.try_emplace(std::move(shape), std::move(nt));
        }
    }
    std::vector<AdjList> res;
    res.reserve(uniq.size());
    for (auto& kv : uniq) res.push_back(std::move(kv.second));
    return res;
}

Graph to_graph(const AdjList& t) {
    Graph g(static_cast<int>(t.size()));
    for (int u = 0; u < g.n; ++u)
        for (int v : t[u])
            if (u < v) g.add_edge(u, v);
    return g;
}

struct TreeMIS { int with_r, without_r; int best() const { return std::max(with_r, without_r); } };
TreeMIS tree_mis(const AdjList& t, int v, int p) {
    int w = 1, wo = 0;
    for (int c : t[v]) {
        if (c == p) continue;
        auto sub = tree_mis(t, c, v);
        w += sub.without_r;
        wo += sub.best();
    }
    return {w, wo};
}

int exact_fs_two_holes(const Graph& g, int h1, int h2) {
    int n = g.n;
    if (n <= 2) return 0;
    uint32_t full = (1u << n) - 1;
    uint32_t s0 = full ^ (1u << h1) ^ (1u << h2);
    std::vector<uint8_t> vis(1u << n, 0);
    auto is_indep = [&](uint32_t s) {
        for (int i = 0; i < n; ++i)
            if (((s >> i) & 1u) && (g.adj[i] & s)) return false;
        return true;
    };
    if (is_indep(s0)) return n - 2;
    std::vector<uint32_t> cur = {s0}, nxt;
    vis[s0] = 1;
    for (int k = n - 2; k >= 2; --k) {
        nxt.clear();
        for (uint32_t s : cur) {
            for (int y = 0; y < n; ++y) {
                if (!((s >> y) & 1u)) continue;
                uint32_t xm = g.adj[y] & s;
                uint32_t zm = g.adj[y] & (full ^ s);
                if (!xm || !zm) continue;
                for (int x = 0; x < n; ++x) if ((xm >> x) & 1u)
                    for (int z = 0; z < n; ++z) if ((zm >> z) & 1u) {
                        uint32_t ns = s ^ (1u << x) ^ (1u << y) ^ (1u << z);
                        if (!vis[ns]) {
                            vis[ns] = 1;
                            if (is_indep(ns)) return k - 1;
                            nxt.push_back(ns);
                        }
                    }
            }
        }
        cur.swap(nxt);
        if (cur.empty()) break;
    }
    return 1;
}

int main() {
    FsSolver solver;
    std::vector<AdjList> trees = { {{1}, {0}} };
    long long ce_p1 = 0, ce_p2 = 0, ce_p3 = 0, ce_d2 = 0, ce_d3 = 0;

    for (int n = 2; n <= 12; ++n) {
        if (n > 2) trees = next_trees(trees);
        for (const auto& t : trees) {
            Graph g = to_graph(t);
            int alpha = tree_mis(t, 0, -1).best();
            std::vector<int> fsh(n);
            for (int v = 0; v < n; ++v) {
                fsh[v] = solver.exact_fs_hole(g, v);
                if (2 * fsh[v] < alpha - 1) ce_p3++;
            }
            for (int u = 0; u < n; ++u) {
                int best_nbr = -1e9;
                for (int v : t[u]) {
                    best_nbr = std::max(best_nbr, fsh[u] + fsh[v]);
                    if (fsh[u] + fsh[v] < alpha) ce_p1++;
                    if (u < v) {
                        int f2 = exact_fs_two_holes(g, u, v);
                        if (2 * f2 < alpha - 1) ce_d2++;
                        if (fsh[u] + f2 < alpha) ce_d3++;
                        if (fsh[v] + f2 < alpha) ce_d3++;
                    }
                }
                if (best_nbr < alpha + 1) ce_p2++;
            }
        }
    }
    std::cout << "Exhaustive check n=2..12: P1_ce=" << ce_p1 << " P2_ce=" << ce_p2
              << " P3_ce=" << ce_p3 << " D2_ce=" << ce_d2 << " D3_ce=" << ce_d3 << "\n";

    // Also random Prufer trees n=13..18
    std::mt19937 rng(20261207);
    for (int n : {13, 14, 15, 16, 17, 18}) {
        int trials = (n <= 15) ? 100 : 30;
        for (int it = 0; it < trials; ++it) {
            std::vector<int> prufer(n - 2);
            for (int i = 0; i < n - 2; ++i) prufer[i] = rng() % n;
            std::vector<int> deg(n, 1);
            for (int x : prufer) deg[x]++;
            Graph g(n);
            for (int x : prufer) {
                for (int i = 0; i < n; ++i) {
                    if (deg[i] == 1) { g.add_edge(i, x); deg[i]--; deg[x]--; break; }
                }
            }
            int u0 = -1, v0 = -1;
            for (int i = 0; i < n; ++i) if (deg[i] == 1) { if (u0 == -1) u0 = i; else v0 = i; }
            g.add_edge(u0, v0);
            int alpha = exact_alpha(g);
            std::vector<int> fsh(n);
            for (int v = 0; v < n; ++v) {
                fsh[v] = solver.exact_fs_hole(g, v);
                if (2 * fsh[v] < alpha - 1) ce_p3++;
            }
            for (int u = 0; u < n; ++u) {
                int best_nbr = -1e9;
                for (int v = 0; v < n; ++v) {
                    if (!g.has_edge(u, v)) continue;
                    best_nbr = std::max(best_nbr, fsh[u] + fsh[v]);
                    if (fsh[u] + fsh[v] < alpha) ce_p1++;
                    if (u < v) {
                        int f2 = exact_fs_two_holes(g, u, v);
                        if (2 * f2 < alpha - 1) ce_d2++;
                        if (fsh[u] + f2 < alpha) ce_d3++;
                        if (fsh[v] + f2 < alpha) ce_d3++;
                    }
                }
                if (best_nbr < alpha + 1) ce_p2++;
            }
        }
    }
    std::cout << "After random n=13..18: P1_ce=" << ce_p1 << " P2_ce=" << ce_p2
              << " P3_ce=" << ce_p3 << " D2_ce=" << ce_d2 << " D3_ce=" << ce_d3 << "\n";
    return 0;
}
