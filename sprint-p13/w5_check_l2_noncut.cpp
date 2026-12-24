#include "fs_solver.hpp"
#include <iostream>
#include <vector>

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
    long long noncut_cases = 0, noncut_fail = 0, noncut_deg2_fail = 0;
    for (int n = 3; n <= 6; ++n) {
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
            for (int r = 0; r < n; ++r) {
                Graph bm(n - 1);
                for (int u = 0; u < n; ++u) if (u != r)
                    for (int v = u + 1; v < n; ++v) if (v != r && g.has_edge(u, v))
                        bm.add_edge(u - (u > r), v - (v > r));
                if (!bm.is_connected()) continue; // r is NOT a cut-vertex!
                int abm = exact_alpha(bm);
                if (ag == abm + 1) {
                    noncut_cases++;
                    int fs_r, fs_no_r, fs_no_Nr;
                    analyze_r(g, r, fs_r, fs_no_r, fs_no_Nr);
                    if (fs_no_Nr < (abm + 1) / 2) {
                        noncut_fail++;
                        if (std::popcount(g.adj[r]) >= 2) noncut_deg2_fail++;
                        if (noncut_fail <= 20) {
                            std::cout << "[L2 non-cut FAIL] n=" << n << " r=" << r << " deg=" << std::popcount(g.adj[r])
                                      << " abm=" << abm << " fs_no_Nr=" << fs_no_Nr << " edges: ";
                            print_edges(g); std::cout << "\n";
                        }
                    }
                }
            }
        }
    }
    std::cout << "Non-cut L2 n<=6: cases=" << noncut_cases
              << " fail=" << noncut_fail << " deg>=2 fail=" << noncut_deg2_fail << "\n";
    return 0;
}
