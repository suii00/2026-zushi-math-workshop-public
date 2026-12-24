#pragma once

#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <numeric>
#include <vector>

struct Graph {
    int n = 0;
    std::vector<uint64_t> adj;

    Graph() = default;
    explicit Graph(int n_) : n(n_), adj(n_, 0) {}

    void add_edge(int u, int v) {
        if (u == v) return;
        adj[u] |= (uint64_t{1} << v);
        adj[v] |= (uint64_t{1} << u);
    }

    void remove_edge(int u, int v) {
        adj[u] &= ~(uint64_t{1} << v);
        adj[v] &= ~(uint64_t{1} << u);
    }

    bool has_edge(int u, int v) const {
        return (adj[u] >> v) & 1u;
    }

    int edge_count() const {
        int sum = 0;
        for (int i = 0; i < n; ++i) sum += std::popcount(adj[i]);
        return sum / 2;
    }

    bool is_connected() const {
        if (n <= 1) return true;
        uint64_t vis = 1;
        uint64_t frontier = 1;
        while (frontier) {
            uint64_t next = 0;
            while (frontier) {
                int u = std::countr_zero(frontier);
                frontier &= frontier - 1;
                next |= adj[u];
            }
            frontier = next & ~vis;
            vis |= frontier;
        }
        uint64_t full = (n == 64) ? ~uint64_t{0} : ((uint64_t{1} << n) - 1);
        return vis == full;
    }
};

inline bool is_independent_mask(uint64_t mask, const std::vector<uint64_t>& adj) {
    uint64_t m = mask;
    while (m) {
        int u = std::countr_zero(m);
        m &= m - 1;
        if (adj[u] & mask) return false;
    }
    return true;
}

// Fast exact Maximum Independent Set (alpha(G)) for n <= 64.
// Also returns one maximum independent set mask via out_mis if non-null.
inline int exact_alpha(const Graph& g, uint64_t* out_mis = nullptr) {
    int best = 0;
    uint64_t best_mask = 0;
    uint64_t all = (g.n == 64) ? ~uint64_t{0} : ((uint64_t{1} << g.n) - 1);

    auto dfs = [&](auto&& self, uint64_t cand, uint64_t cur_mask, int cur_sz) -> void {
        // Reduce degree 0 and degree 1 vertices in cand
        while (cand) {
            int rem = std::popcount(cand);
            if (cur_sz + rem <= best) return;

            int min_deg = 100, min_v = -1;
            int max_deg = -1, max_v = -1;
            uint64_t m = cand;
            while (m) {
                int v = std::countr_zero(m);
                m &= m - 1;
                int d = std::popcount(g.adj[v] & cand);
                if (d < min_deg) {
                    min_deg = d;
                    min_v = v;
                }
                if (d > max_deg) {
                    max_deg = d;
                    max_v = v;
                }
            }
            if (min_deg == 0) {
                cur_mask |= (uint64_t{1} << min_v);
                cur_sz++;
                cand &= ~(uint64_t{1} << min_v);
                continue;
            }
            if (min_deg == 1) {
                cur_mask |= (uint64_t{1} << min_v);
                cur_sz++;
                cand &= ~((uint64_t{1} << min_v) | g.adj[min_v]);
                continue;
            }
            // Branch on max_v
            // Branch 1: include max_v
            self(self, cand & ~((uint64_t{1} << max_v) | g.adj[max_v]),
                 cur_mask | (uint64_t{1} << max_v), cur_sz + 1);
            // Branch 2: exclude max_v
            cand &= ~(uint64_t{1} << max_v);
        }
        if (cur_sz > best) {
            best = cur_sz;
            best_mask = cur_mask;
        }
    };

    dfs(dfs, all, 0, 0);
    if (out_mis) *out_mis = best_mask;
    return best;
}

// Reusable workspace for exact bitmask Fs(G) solver (supports n <= 26).
struct FsSolver {
    std::vector<uint64_t> vis;
    std::vector<uint32_t> cur_layer;
    std::vector<uint32_t> next_layer;

    void ensure_size(int n) {
        size_t words = (size_t{1} << n) / 64;
        if (words == 0) words = 1;
        if (vis.size() < words) vis.resize(words);
    }

    // Exact Fs(G) = max over all starting holes h of Fs(G, h).
    // Requires g.is_connected() and 2 <= g.n <= 26.
    int exact_fs(const Graph& g, uint32_t* out_terminal = nullptr) {
        const int n = g.n;
        if (n <= 1) return n;
        ensure_size(n);
        size_t words = (size_t{1} << n) / 64;
        if (words == 0) words = 1;
        std::memset(vis.data(), 0, words * sizeof(uint64_t));

        uint32_t adj32[32];
        for (int i = 0; i < n; ++i) adj32[i] = static_cast<uint32_t>(g.adj[i]);
        const uint32_t full = (uint32_t{1} << n) - 1;

        auto is_indep = [&](uint32_t s) -> bool {
            uint32_t m = s;
            while (m) {
                int u = std::countr_zero(m);
                m &= m - 1;
                if (adj32[u] & s) return false;
            }
            return true;
        };

        cur_layer.clear();
        for (int h = 0; h < n; ++h) {
            uint32_t s = full ^ (uint32_t{1} << h);
            if (is_indep(s)) {
                if (out_terminal) *out_terminal = s;
                return n - 1;
            }
            vis[s >> 6] |= (uint64_t{1} << (s & 63));
            cur_layer.push_back(s);
        }

        for (int k = n - 1; k >= 2; --k) {
            next_layer.clear();
            for (uint32_t s : cur_layer) {
                uint32_t pegs = s;
                uint32_t holes = full ^ s;
                while (pegs) {
                    int y = std::countr_zero(pegs);
                    pegs &= pegs - 1;
                    uint32_t x_mask = adj32[y] & s;
                    if (!x_mask) continue;
                    uint32_t z_mask = adj32[y] & holes;
                    if (!z_mask) continue;
                    uint32_t base = s ^ (uint32_t{1} << y);
                    while (x_mask) {
                        int x = std::countr_zero(x_mask);
                        x_mask &= x_mask - 1;
                        uint32_t bx = base ^ (uint32_t{1} << x);
                        uint32_t zm = z_mask;
                        while (zm) {
                            int z = std::countr_zero(zm);
                            zm &= zm - 1;
                            uint32_t nxt = bx | (uint32_t{1} << z);
                            uint64_t bit = uint64_t{1} << (nxt & 63);
                            if (!(vis[nxt >> 6] & bit)) {
                                vis[nxt >> 6] |= bit;
                                if (is_indep(nxt)) {
                                    if (out_terminal) *out_terminal = nxt;
                                    return k - 1;
                                }
                                next_layer.push_back(nxt);
                            }
                        }
                    }
                }
            }
            cur_layer.swap(next_layer);
            if (cur_layer.empty()) break;
        }
        return 1;
    }

    // Exact Fs(G, h) for a specific starting hole h.
    int exact_fs_hole(const Graph& g, int hole) {
        const int n = g.n;
        if (n <= 1) return n;
        ensure_size(n);
        size_t words = (size_t{1} << n) / 64;
        if (words == 0) words = 1;
        std::memset(vis.data(), 0, words * sizeof(uint64_t));

        uint32_t adj32[32];
        for (int i = 0; i < n; ++i) adj32[i] = static_cast<uint32_t>(g.adj[i]);
        const uint32_t full = (uint32_t{1} << n) - 1;

        auto is_indep = [&](uint32_t s) -> bool {
            uint32_t m = s;
            while (m) {
                int u = std::countr_zero(m);
                m &= m - 1;
                if (adj32[u] & s) return false;
            }
            return true;
        };

        cur_layer.clear();
        uint32_t s0 = full ^ (uint32_t{1} << hole);
        if (is_indep(s0)) return n - 1;
        vis[s0 >> 6] |= (uint64_t{1} << (s0 & 63));
        cur_layer.push_back(s0);

        for (int k = n - 1; k >= 2; --k) {
            next_layer.clear();
            for (uint32_t s : cur_layer) {
                uint32_t pegs = s;
                uint32_t holes = full ^ s;
                while (pegs) {
                    int y = std::countr_zero(pegs);
                    pegs &= pegs - 1;
                    uint32_t x_mask = adj32[y] & s;
                    if (!x_mask) continue;
                    uint32_t z_mask = adj32[y] & holes;
                    if (!z_mask) continue;
                    uint32_t base = s ^ (uint32_t{1} << y);
                    while (x_mask) {
                        int x = std::countr_zero(x_mask);
                        x_mask &= x_mask - 1;
                        uint32_t bx = base ^ (uint32_t{1} << x);
                        uint32_t zm = z_mask;
                        while (zm) {
                            int z = std::countr_zero(zm);
                            zm &= zm - 1;
                            uint32_t nxt = bx | (uint32_t{1} << z);
                            uint64_t bit = uint64_t{1} << (nxt & 63);
                            if (!(vis[nxt >> 6] & bit)) {
                                vis[nxt >> 6] |= bit;
                                if (is_indep(nxt)) return k - 1;
                                next_layer.push_back(nxt);
                            }
                        }
                    }
                }
            }
            cur_layer.swap(next_layer);
            if (cur_layer.empty()) break;
        }
        return 1;
    }

    // Compute full reachability bitset (all states reachable from ANY single-hole state).
    // Results are stored in this->vis.
    void compute_all_reachable(const Graph& g) {
        const int n = g.n;
        ensure_size(n);
        size_t words = (size_t{1} << n) / 64;
        if (words == 0) words = 1;
        std::memset(vis.data(), 0, words * sizeof(uint64_t));

        uint32_t adj32[32];
        for (int i = 0; i < n; ++i) adj32[i] = static_cast<uint32_t>(g.adj[i]);
        const uint32_t full = (uint32_t{1} << n) - 1;

        cur_layer.clear();
        for (int h = 0; h < n; ++h) {
            uint32_t s = full ^ (uint32_t{1} << h);
            vis[s >> 6] |= (uint64_t{1} << (s & 63));
            cur_layer.push_back(s);
        }

        for (int k = n - 1; k >= 2; --k) {
            next_layer.clear();
            for (uint32_t s : cur_layer) {
                uint32_t pegs = s;
                uint32_t holes = full ^ s;
                while (pegs) {
                    int y = std::countr_zero(pegs);
                    pegs &= pegs - 1;
                    uint32_t x_mask = adj32[y] & s;
                    if (!x_mask) continue;
                    uint32_t z_mask = adj32[y] & holes;
                    if (!z_mask) continue;
                    uint32_t base = s ^ (uint32_t{1} << y);
                    while (x_mask) {
                        int x = std::countr_zero(x_mask);
                        x_mask &= x_mask - 1;
                        uint32_t bx = base ^ (uint32_t{1} << x);
                        uint32_t zm = z_mask;
                        while (zm) {
                            int z = std::countr_zero(zm);
                            zm &= zm - 1;
                            uint32_t nxt = bx | (uint32_t{1} << z);
                            uint64_t bit = uint64_t{1} << (nxt & 63);
                            if (!(vis[nxt >> 6] & bit)) {
                                vis[nxt >> 6] |= bit;
                                next_layer.push_back(nxt);
                            }
                        }
                    }
                }
            }
            cur_layer.swap(next_layer);
            if (cur_layer.empty()) break;
        }
    }

    bool is_reachable(uint32_t mask) const {
        return (vis[mask >> 6] >> (mask & 63)) & 1u;
    }
};

inline void print_edges(const Graph& g, std::ostream& os = std::cout) {
    bool first = true;
    for (int u = 0; u < g.n; ++u) {
        for (int v = u + 1; v < g.n; ++v) {
            if (g.has_edge(u, v)) {
                if (!first) os << ' ';
                os << u << '-' << v;
                first = false;
            }
        }
    }
}
