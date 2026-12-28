// Reverse the jumps and exchange holes with pegs. No graph or game library.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error This check requires assertions.
#endif

namespace {
constexpr int limit = 9;
using Graph = std::array<int, limit>;
struct Stats {
    int graphs = 0, holes = 0, leaves = 0, one = 0, two = 0, equal = 0;
};

int size(int s) { return std::popcount(static_cast<unsigned>(s)); }
int index_of(int s) { return std::countr_zero(static_cast<unsigned>(s)); }

void insert(Graph &g, int i, int j) {
    g[i] |= 1 << j;
    g[j] |= 1 << i;
}

void check(int n, const Graph &g, Stats &stats) {
    const int full = (1 << n) - 1;
    int reached = 1;
    for (int round = 0; round < n; ++round)
        for (int i = 0; i < n; ++i)
            if ((reached >> i) & 1) reached |= g[i];
    if (reached != full) return;
    ++stats.graphs;

    // end[p] lists all vertices at which p can leave a single peg.
    std::array<int, 1 << limit> end{};
    for (int count = 1; count <= n; ++count) {
        for (int p = 1; p <= full; ++p) {
            if (size(p) != count) continue;
            if (count == 1) {
                end[p] = p;
                continue;
            }
            for (int free = full ^ p; free; free &= free - 1) {
                int c = index_of(free);
                for (int mid = p & g[c]; mid; mid &= mid - 1) {
                    int b = index_of(mid);
                    for (int src = p & g[b]; src; src &= src - 1) {
                        int after = p ^ (1 << c) ^ (1 << b) ^ (src & -src);
                        end[p] |= end[after];
                    }
                }
            }
        }
    }

    std::array<int, limit> score{};
    std::vector<int> maxima;
    int alpha = 0;
    for (int I = 1; I <= full; ++I) {
        bool stable = true;
        for (int s = I; s; s &= s - 1)
            if (g[index_of(s)] & I) stable = false;
        if (!stable) continue;
        if (size(I) > alpha) {
            alpha = size(I);
            maxima.clear();
        }
        if (size(I) == alpha) maxima.push_back(I);
        for (int z = end[full ^ I]; z; z &= z - 1) {
            int i = index_of(z);
            score[i] = std::max(score[i], size(I));
        }
    }
    int low = 0;
    for (int i = 0; i < n; ++i) {
        ++stats.holes;
        if (size(g[i]) == 1) ++stats.leaves;
        assert(2 * score[i] >= alpha - 1);
        if (2 * score[i] < alpha) {
            low |= 1 << i;
            int leaves = 0;
            for (int t = g[i]; t; t &= t - 1)
                if (size(g[index_of(t)]) == 1) ++leaves;
            assert(size(g[i]) == leaves + 1);
            assert(leaves == 1 || leaves == 2);
            if (leaves == 1) ++stats.one;
            else ++stats.two;
        }
    }
    assert(std::any_of(maxima.begin(), maxima.end(),
                       [low](int I) { return !(I & low); }));
    int best = *std::max_element(score.begin(), score.end());
    assert(2 * best >= alpha);
    if (2 * best == alpha) {
        assert(n == 4);
        for (int i = 0; i < n; ++i) assert(size(g[i]) == 2);
        ++stats.equal;
    }
}
}

int main() {
    Stats all;
    for (int n = 2; n <= 7; ++n) {
        for (int code = 0; code < 1 << (n * (n - 1) / 2); ++code) {
            Graph g{};
            int mask = code;
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < i; ++j, mask >>= 1)
                    if (mask & 1) insert(g, i, j);
            check(n, g, all);
        }
    }
    std::cout << "labelled " << all.graphs << ' ' << all.holes << ' '
              << all.leaves << ' ' << all.one << ' ' << all.two << ' '
              << all.equal << '\n';

    // Two supports with two leaves each, and three disjoint K2 components
    // outside the closed neighbourhood of vertex 0.
    Stats extra;
    Graph tree{}, theta{};
    for (int i = 0; i < 3; ++i) insert(tree, i, i+1);
    for (int i = 4; i < 8; ++i) insert(tree, i, i < 6 ? 0 : 3);
    check(8, tree, extra);
    insert(theta, 0, 1);
    insert(theta, 0, 2);
    for (int i = 3; i <= 7; i += 2) {
        insert(theta, 1, i);
        insert(theta, i, i+1);
        insert(theta, i+1, 2);
    }
    check(9, theta, extra);
    assert(extra.two == 2);
    std::cout << "separate " << extra.graphs << ' ' << extra.holes << ' '
              << extra.leaves << ' ' << extra.one << ' ' << extra.two << ' '
              << extra.equal << '\n';
}
