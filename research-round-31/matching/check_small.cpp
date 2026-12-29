// Independent direct game calculation for Small.md. All edges other than
// the prescribed matching and the forbidden edges of I are optional.
#include <algorithm>
#include <bit>
#include <cassert>
#include <iostream>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error "Assertions are required for this test."
#endif

namespace {
constexpr int limit = 8;
int adj[limit], cache[1 << limit];

int first(int mask) {
    return std::countr_zero(static_cast<unsigned>(mask));
}

int finish(int occupied) {
    int& result = cache[occupied];
    if (result >= 0) return result;
    bool independent = true;
    for (int centers = occupied; centers; centers &= centers - 1) {
        int middle = first(centers);
        int sources = adj[middle] & occupied;
        int holes = adj[middle] & ~occupied;
        if (sources) independent = false;
        for (int s = sources; s; s &= s - 1) {
            for (int h = holes; h; h &= h - 1) {
                int next = occupied ^ (1 << middle) ^ (s & -s) ^ (h & -h);
                result = std::max(result, finish(next));
            }
        }
    }
    if (result < 0) {
        assert(independent);
        result = std::popcount(static_cast<unsigned>(occupied));
    }
    return result;
}

bool connected(int full) {
    int old = 0, reached = 1;
    while (reached != old) {
        old = reached;
        for (int s = old; s; s &= s - 1) reached |= adj[first(s)];
    }
    return reached == full;
}

void connect(int i, int j) {
    adj[i] |= 1 << j;
    adj[j] |= 1 << i;
}
}

int main() {
    for (int n = 2; n <= limit; ++n) {
        int boards = 0, roots = 0, sharp = 0;
        const int full = (1 << n) - 1;
        for (int m = 1; m <= n / 2; ++m) {
            const int alpha = n - m;
            std::vector<std::pair<int,int>> optional;
            for (int i = 0; i < m; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (j != i + m) optional.emplace_back(i, j);
            for (int u = 0; u < (1 << optional.size()); ++u) {
                std::fill(adj, adj + n, 0);
                for (int i = 0; i < m; ++i) connect(i, i + m);
                for (int s = u; s; s &= s - 1) {
                    auto [i, j] = optional[first(s)];
                    connect(i, j);
                }
                if (!connected(full)) continue;
                ++boards;
                std::fill(cache, cache + full + 1, -1);
                for (int x = 0; x < n; ++x) {
                    ++roots;
                    int start = full ^ (1 << x);
                    int g = finish(start);
                    for (int w = adj[x]; w; w &= w - 1)
                        g = std::max(g, 1 + finish(start ^ (w & -w)));
                    assert(4 * (alpha - g) <= n - 1);
                    if (alpha - g == (n - 1) / 4) ++sharp;
                }
            }
        }
        std::cout << n << " " << boards << " " << roots << " " << sharp << "\n";
    }
}
