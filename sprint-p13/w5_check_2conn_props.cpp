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
            if (tin[v] != -1) {
                low[u] = std::min(low[u], tin[v]);
            } else {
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

int exact_fs_two_holes(const Graph& g, int u, int v) {
    const int n = g.n;
    if (n <= 2) return 0;
    uint32_t adj32[32];
    for (int i = 0; i < n; ++i) adj32[i] = static_cast<uint32_t>(g.adj[i]);
    const uint32_t full = (1u << n) - 1;
    std::vector<uint64_t> vis((1u << n) / 64 + 1, 0);
    auto is_indep = [&](uint32_t s) {
        uint32_t m = s;
        while (m) { int x = std::countr_zero(m); m &= m - 1; if (adj32[x] & s) return false; }
        return true;
    };
    uint32_t s0 = full ^ (1u << u) ^ (1u << v);
    if (is_indep(s0)) return n - 2;
    vis[s0 >> 6] |= (1ull << (s0 & 63));
    std::vector<uint32_t> cur = {s0}, nxt;
    for (int k = n - 2; k >= 2; --k) {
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
                        uint64_t bit = 1ull << (ns & 63);
                        if (!(vis[ns >> 6] & bit)) {
                            vis[ns >> 6] |= bit;
                            if (is_indep(ns)) return k - 1;
                            nxt.push_back(ns);
                        }
                    }
                }
            }
        }
        cur.swap(nxt);
        if (cur.empty()) break;
    }
    return 1;
}

void analyze_r(const Graph& g, int r, int& fs_r, int& fs_no_r, int& fs_no_Nr) {
    const int n = g.n;
    uint32_t adj32[32];
    for (int i = 0; i < n; ++i) adj32[i] = static_cast<uint32_t>(g.adj[i]);
    const uint32_t full = (1u << n) - 1;
    const uint32_t Nr = adj32[r] | (1u << r);
    std::vector<uint64_t> vis((1u << n) / 64 + 1, 0);
    auto is_indep = [&](uint32_t s) {
        uint32_t m = s;
        while (m) { int x = std::countr_zero(m); m &= m - 1; if (adj32[x] & s) return false; }
        return true;
    };
    uint32_t s0 = full ^ (1u << r);
    vis[s0 >> 6] |= (1ull << (s0 & 63));
    std::vector<uint32_t> cur = {s0}, nxt;
    fs_r = fs_no_r = fs_no_Nr = -1;
    auto rec = [&](uint32_t s) {
        if (!is_indep(s)) return;
        int sz = std::popcount(s);
        fs_r = std::max(fs_r, sz);
        if (!((s >> r) & 1u)) {
            fs_no_r = std::max(fs_no_r, sz);
            if ((s & Nr) == 0) fs_no_Nr = std::max(fs_no_Nr, sz);
        }
    };
    rec(s0);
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
                        uint64_t bit = 1ull << (ns & 63);
                        if (!(vis[ns >> 6] & bit)) {
                            vis[ns >> 6] |= bit;
                            rec(ns);
                            nxt.push_back(ns);
                        }
                    }
                }
            }
        }
        cur.swap(nxt);
        if (cur.empty()) break;
    }
}

int main() {
    FsSolver solver;
    long long two_conn = 0;
    long long fail_fs_r_ceil = 0; // Fs(B, r) < ceil(alpha(B)/2)
    long long fail_fs_no_r_case1_ceil = 0; // alpha(B)==alpha(B-r), fs_no_r < ceil(alpha(B)/2)
    long long fail_fs_no_r_case1_floor = 0;
    long long fail_diam2 = 0, fail_diam3 = 0, fail_star = 0, fail_p3 = 0;
    long long conn_n6 = 0, conn_fail_diam2 = 0, conn_fail_diam3 = 0, conn_fail_l1 = 0;

    for (int n = 3; n <= 7; ++n) {
        std::vector<std::pair<int,int>> pairs;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                pairs.emplace_back(u, v);
        int M = (int)pairs.size();
        for (uint32_t mask = 0; mask < (1u << M); ++mask) {
            if (std::popcount(mask) < n - 1) continue;
            Graph g(n);
            for (int i = 0; i < M; ++i)
                if ((mask >> i) & 1) g.add_edge(pairs[i].first, pairs[i].second);
            if (!g.is_connected()) continue;
            int ag = exact_alpha(g);
            bool b2 = is_2connected(g);
            if (n <= 6) {
                conn_n6++;
                int fsh[10];
                for (int r = 0; r < n; ++r) fsh[r] = solver.exact_fs_hole(g, r);
                for (int r = 0; r < n; ++r) {
                    Graph bm(n - 1);
                    for (int u = 0; u < n; ++u) if (u != r)
                        for (int v = u + 1; v < n; ++v) if (v != r && g.has_edge(u, v))
                            bm.add_edge(u - (u > r), v - (v > r));
                    if (ag == exact_alpha(bm) + 1 && fsh[r] < (ag + 1) / 2) conn_fail_l1++;
                }
                for (auto [u, v] : pairs) if (g.has_edge(u, v)) {
                    int f2 = exact_fs_two_holes(g, u, v);
                    if (2 * f2 < ag - 1) conn_fail_diam2++;
                    if (fsh[u] + f2 < ag || fsh[v] + f2 < ag) conn_fail_diam3++;
                }
            }
            if (!b2) continue;
            two_conn++;
            int fsh[10];
            for (int r = 0; r < n; ++r) {
                int fs_r, fs_no_r, fs_no_Nr;
                analyze_r(g, r, fs_r, fs_no_r, fs_no_Nr);
                fsh[r] = fs_r;
                if (2 * fs_r < ag - 1) fail_p3++;
                if (fs_r < (ag + 1) / 2) {
                    fail_fs_r_ceil++;
                    if (fail_fs_r_ceil <= 5) {
                        std::cout << "[Fs(B,r) < ceil] n=" << n << " r=" << r << " a=" << ag << " fs_r=" << fs_r << " edges: ";
                        print_edges(g); std::cout << "\n";
                    }
                }
                Graph bm(n - 1);
                for (int u = 0; u < n; ++u) if (u != r)
                    for (int v = u + 1; v < n; ++v) if (v != r && g.has_edge(u, v))
                        bm.add_edge(u - (u > r), v - (v > r));
                int abm = exact_alpha(bm);
                if (ag == abm) {
                    if (fs_no_r < (ag + 1) / 2) {
                        fail_fs_no_r_case1_ceil++;
                        if (fail_fs_no_r_case1_ceil <= 5) {
                            std::cout << "[Case1 fs_no_r < ceil] n=" << n << " r=" << r << " a=" << ag << " fs_no_r=" << fs_no_r << " fs_r=" << fs_r << " edges: ";
                            print_edges(g); std::cout << "\n";
                        }
                    }
                    if (fs_no_r < ag / 2) fail_fs_no_r_case1_floor++;
                }
            }
            for (auto [u, v] : pairs) if (g.has_edge(u, v)) {
                if (fsh[u] + fsh[v] < ag) fail_star++;
                int f2 = exact_fs_two_holes(g, u, v);
                if (2 * f2 < ag - 1) fail_diam2++;
                if (fsh[u] + f2 < ag || fsh[v] + f2 < ag) fail_diam3++;
            }
        }
    }
    std::cout << "Connected n<=6 (" << conn_n6 << "): fail_L1=" << conn_fail_l1
              << " fail_diam2=" << conn_fail_diam2 << " fail_diam3=" << conn_fail_diam3 << "\n";
    std::cout << "2-conn n<=7 (" << two_conn << "): fail_star=" << fail_star
              << " fail_p3=" << fail_p3 << " fail_diam2=" << fail_diam2 << " fail_diam3=" << fail_diam3 << "\n";
    std::cout << "  fail_fs_r_ceil=" << fail_fs_r_ceil
              << " fail_fs_no_r_case1_ceil=" << fail_fs_no_r_case1_ceil
              << " fail_fs_no_r_case1_floor=" << fail_fs_no_r_case1_floor << "\n";
    return 0;
}
