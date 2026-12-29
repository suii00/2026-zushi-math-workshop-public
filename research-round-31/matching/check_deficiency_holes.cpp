// Every labelled simple graph and every nonempty proper initial hole set.
// No spanning-tree or block search.
#ifdef NDEBUG
#error "Assertions must be enabled"
#endif

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>

namespace {
constexpr int limit = 7, capacity = 1 << limit;
int n, full;
std::array<int, limit> adj;
std::array<int, capacity> matching, alpha, best;
std::uint64_t graphs, starts, equalities, barriers, tests;

int first(int s) { return std::countr_zero(unsigned(s)); }
int size(int s) { return std::popcount(unsigned(s)); }

int component(int mask) {
    int seen = mask & -mask;
    for (int q = seen; q;) {
        int v = first(q);
        q &= q - 1;
        q |= adj[v] & mask & ~seen;
        seen |= q;
    }
    return seen;
}

// Check every set S attaining the deficiency with factor-critical
// components only. The play values were computed independently of S.
void check_set(int removed, int deficiency) {
    int count = 0;
    std::array<int, limit> parts;
    for (int rem = full ^ removed; rem;) {
        int part = component(rem);
        if (!(size(part) & 1)) return;
        for (int p = part; p; p &= p-1)
            if (2*matching[part ^ (p & -p)] != size(part)-1) return;
        parts[count++] = part;
        rem ^= part;
    }
    if (count - size(removed) != deficiency) return;
    ++barriers;
    // Hall deficiency of the bipartite graph between any subset of
    // these components and S. Include the empty subset in the maximum.
    std::array<int, capacity> neighbours{}, delta{};
    for (int subset = 1; subset < (1 << count); ++subset) {
        int b = neighbours[subset & (subset-1)];
        for (int p = parts[first(subset)]; p; p &= p-1) b |= adj[first(p)] & removed;
        neighbours[subset] = b;
        int value = size(subset) - size(b);
        for (int p = subset; p; p &= p-1)
            value = std::max(value, delta[subset ^ (p & -p)]);
        delta[subset] = value;
    }
    for (int s = 1; s < full; ++s) {
        int empty = 0;
        for (int i = 0; i < count; ++i) if (!(parts[i] & s)) empty |= 1 << i;
        int q = size(empty);
        assert(delta[empty] <= std::max(0, q-1));
        assert(delta[empty] <= n - size(s) - 2*matching[full ^ s]);
        assert(best[s] >= deficiency - delta[empty]);
        assert(q <= alpha[full ^ s]);
        assert(best[s] >= deficiency - std::max(0, q-1));
        ++tests;
    }
}

void evaluate() {
    ++graphs;
    for (int s = 1; s <= full; ++s) {
        int v = first(s), rest = s & (s-1);
        alpha[s] = std::max(alpha[rest], 1 + alpha[rest & ~adj[v]]);
        matching[s] = matching[rest];
        for (int p = rest & adj[v]; p; p &= p-1)
            matching[s] = std::max(matching[s], 1 + matching[rest ^ (p & -p)]);
    }
    int deficiency = n - 2*matching[full];
    // A jump goes to the previous cardinality, already computed.
    for (int k = 1; k < n; ++k) for (int s = 1; s < full; ++s) {
        if (size(s) != k) continue;
        int result = 0;
        for (int p = s; p; p &= p-1) {
            int v = first(p);
            int filled = adj[v] & s, holes = adj[v] & ~s;
            for (int x = filled; x; x &= x-1)
                for (int y = holes; y; y &= y-1) {
                    int t = s ^ (x & -x) ^ (p & -p) ^ (y & -y);
                    result = std::max(result, best[t]);
                }
        }
        best[s] = result == 0 ? k : result;
        int lower = deficiency + 1 - alpha[full ^ s];
        assert(best[s] >= lower);
        ++starts;
        if (best[s] == lower) ++equalities;
    }
    auto previous = barriers;
    for (int removed = 0; removed < full; ++removed)
        if (size(removed) <= matching[full]) check_set(removed, deficiency);
    assert(barriers > previous);
}
}  // namespace

int main() {
    for (n = 2; n <= limit; ++n) {
        full = (1 << n) - 1;
        graphs = starts = equalities = barriers = tests = 0;
        int count = 1 << (n*(n-1)/2);
        for (int code = 0; code < count; ++code) {
            adj.fill(0);
            int bit = 1;
            for (int i = 0; i < n; ++i) for (int j = 0; j < i; ++j) {
                if (code & bit) {
                    adj[i] |= 1 << j;
                    adj[j] |= 1 << i;
                }
                bit <<= 1;
            }
            if (component(full) == full) evaluate();
        }
        std::cout << n << ' ' << graphs << ' ' << starts << ' '
                  << equalities << ' ' << barriers << ' ' << tests << std::endl;
    }
}
