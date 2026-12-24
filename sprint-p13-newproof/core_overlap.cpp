// Core-overlap edge-sum check for Fool's Solitaire on small graphs.
//
// Claim tested: for every edge uv of a connected graph G there are terminal states S_u, S_v
// (reachable from the single starting hole u, resp. v) with |S_u| + |S_v| >= alpha(G) and
// S_u ∩ S_v ⊆ core(G), where core(G) is the set of vertices lying in every maximum independent set.
//
// Usage: core_overlap <n> <conn|2conn> [threads]
//   conn  : every labelled connected graph on n vertices (use for n <= 6; matches probe.py graphs)
//   2conn : every labelled 2-connected graph on n vertices whose degree sequence is non-increasing
//           in the vertex labels. Every isomorphism class has at least one such labelling, so all
//           2-connected graphs are covered (some classes several times).
// Build: c++ -O2 -std=c++20 -pthread core_overlap.cpp -o core_overlap
#include <atomic>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

struct Totals {
    uint64_t graphs = 0, edges = 0, plain_fail = 0, core_fail = 0, empty_core = 0, fs_sum = 0;
};

static int N;
static bool TWO_CONN;
static std::mutex out_mu;
static std::atomic<int> printed{0};

static bool connected_without(const uint32_t* adj, int skip) {
    uint32_t all = ((1u << N) - 1) & ~(skip >= 0 ? (1u << skip) : 0u);
    uint32_t seen = all & (~all + 1), frontier = seen;
    while (frontier) {
        int v = std::countr_zero(frontier);
        frontier &= frontier - 1;
        uint32_t nw = adj[v] & all & ~seen;
        seen |= nw;
        frontier |= nw;
    }
    return seen == all;
}

static void check_graph(const uint32_t* adj, uint64_t mask, Totals& t) {
    const uint32_t full = (1u << N) - 1;
    // moves (x over y into z)
    uint32_t mx[8 * 7 * 6], my[8 * 7 * 6], mz[8 * 7 * 6];
    int nm = 0;
    for (int y = 0; y < N; y++)
        for (int x = 0; x < N; x++)
            if (adj[y] >> x & 1)
                for (int z = 0; z < N; z++)
                    if (z != x && (adj[y] >> z & 1)) { mx[nm] = 1u << x; my[nm] = 1u << y; mz[nm] = 1u << z; nm++; }
    // terminal states reachable from each single hole
    static thread_local std::vector<uint32_t> T[8];
    static thread_local std::vector<uint32_t> stack;
    int fs = 0;
    for (int h = 0; h < N; h++) {
        T[h].clear();
        uint64_t seen[4] = {0, 0, 0, 0};
        uint32_t s0 = full ^ (1u << h);
        seen[s0 >> 6] |= 1ull << (s0 & 63);
        stack.assign(1, s0);
        while (!stack.empty()) {
            uint32_t s = stack.back();
            stack.pop_back();
            bool moved = false;
            for (int i = 0; i < nm; i++)
                if ((s & mx[i]) && (s & my[i]) && !(s & mz[i])) {
                    moved = true;
                    uint32_t u = s ^ mx[i] ^ my[i] ^ mz[i];
                    if (!(seen[u >> 6] >> (u & 63) & 1)) { seen[u >> 6] |= 1ull << (u & 63); stack.push_back(u); }
                }
            if (!moved) { T[h].push_back(s); fs = std::max(fs, std::popcount(s)); }
        }
    }
    // maximum independent sets and their intersection
    int alpha = 0;
    uint32_t core = full;
    for (uint32_t s = 1; s <= full; s++) {
        bool ind = true;
        for (uint32_t r = s; r; r &= r - 1)
            if (adj[std::countr_zero(r)] & s) { ind = false; break; }
        if (!ind) continue;
        int k = std::popcount(s);
        if (k > alpha) { alpha = k; core = s; }
        else if (k == alpha) core &= s;
    }
    const uint32_t noncore = full & ~core;
    t.graphs++;
    t.fs_sum += fs;
    if (core == 0) t.empty_core++;
    for (int u = 0; u < N; u++)
        for (int v = u + 1; v < N; v++)
            if (adj[u] >> v & 1) {
                t.edges++;
                bool plain = false, corek = false;
                for (uint32_t a : T[u]) {
                    for (uint32_t b : T[v])
                        if (std::popcount(a) + std::popcount(b) >= alpha) {
                            plain = true;
                            if (!(a & b & noncore)) { corek = true; break; }
                        }
                    if (corek) break;
                }
                if (!plain) t.plain_fail++;
                if (!corek) {
                    t.core_fail++;
                    if (printed.fetch_add(1) < 10) {
                        std::lock_guard<std::mutex> g(out_mu);
                        std::printf("COUNTEREXAMPLE n=%d edge=(%d,%d) alpha=%d core=0x%x edges:", N, u, v, alpha, core);
                        for (int i = 0; i < N; i++)
                            for (int j = i + 1; j < N; j++)
                                if (adj[i] >> j & 1) std::printf(" %d-%d", i, j);
                        std::printf("\n");
                    }
                }
            }
}

int main(int argc, char** argv) {
    if (argc < 3) { std::fprintf(stderr, "usage: core_overlap <n> <conn|2conn> [threads]\n"); return 2; }
    N = std::atoi(argv[1]);
    TWO_CONN = std::string(argv[2]) == "2conn";
    int threads = argc > 3 ? std::atoi(argv[3]) : 8;
    if (N < 3 || N > 8) { std::fprintf(stderr, "n must be 3..8\n"); return 2; }
    int pu[28], pv[28], np = 0;
    for (int i = 0; i < N; i++)
        for (int j = i + 1; j < N; j++) { pu[np] = i; pv[np] = j; np++; }
    const uint64_t total = 1ull << np;
    std::vector<Totals> res(threads);
    std::vector<std::thread> pool;
    for (int th = 0; th < threads; th++)
        pool.emplace_back([&, th] {
            Totals& t = res[th];
            for (uint64_t mask = th; mask < total; mask += threads) {
                uint32_t adj[8] = {0, 0, 0, 0, 0, 0, 0, 0};
                for (uint64_t r = mask; r; r &= r - 1) {
                    int i = std::countr_zero(r);
                    adj[pu[i]] |= 1u << pv[i];
                    adj[pv[i]] |= 1u << pu[i];
                }
                if (TWO_CONN) {
                    bool ok = true;
                    int prev = 99;
                    for (int v = 0; v < N && ok; v++) {
                        int d = std::popcount(adj[v]);
                        if (d < 2 || d > prev) ok = false;
                        prev = d;
                    }
                    if (!ok || !connected_without(adj, -1)) continue;
                    for (int v = 0; v < N && ok; v++)
                        if (!connected_without(adj, v)) ok = false;
                    if (!ok) continue;
                } else if (!connected_without(adj, -1)) continue;
                check_graph(adj, mask, t);
            }
        });
    for (auto& p : pool) p.join();
    Totals s;
    for (auto& t : res) {
        s.graphs += t.graphs; s.edges += t.edges; s.plain_fail += t.plain_fail;
        s.core_fail += t.core_fail; s.empty_core += t.empty_core; s.fs_sum += t.fs_sum;
    }
    std::printf("n=%d mode=%s graphs=%llu edges=%llu empty_core_graphs=%llu sum_Fs=%llu plain_edge_sum_fails=%llu core_overlap_fails=%llu\n",
                N, argv[2], (unsigned long long)s.graphs, (unsigned long long)s.edges, (unsigned long long)s.empty_core,
                (unsigned long long)s.fs_sum, (unsigned long long)s.plain_fail, (unsigned long long)s.core_fail);
    return 0;
}
