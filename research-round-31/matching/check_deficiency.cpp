// Finite audit of the matching deficiency bound from one or two holes.
// Reuse the DFS tree enumeration of check_fifteen_all.cpp.
#ifdef NDEBUG
#error "Assertions must be enabled"
#endif

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

namespace {
constexpr int limit = 16;
constexpr int separated_limit = 14;
constexpr int capacity = 1 << limit;
using Graph = std::array<int, limit>;
int n, full, holes;
Graph edges, optional;
std::uint64_t epoch, single, paired, separated;
bool distant;
std::array<std::uint64_t, capacity> seen;
std::array<int, capacity> queue;

template<typename F>
void bits(int mask, F f) {
    while (mask) {
        f(std::countr_zero(unsigned(mask)));
        mask &= mask - 1;
    }
}

int matching(int mask) {
    if (!mask) return 0;
    int v = std::countr_zero(unsigned(mask));
    int rem = mask ^ (1 << v);
    int k = matching(rem);
    bits(edges[v] & rem, [&](int u) {
        k = std::max(k, 1 + matching(rem ^ (1 << u)));
    });
    return k;
}

int blockers() {
    ++epoch;
    int required = n - 2*matching(full) - int(distant);
    int tail = 0;
    auto put = [&](int mask) {
        if (seen[mask] == epoch) return;
        seen[mask] = epoch;
        queue[tail++] = mask;
    };
    put(full ^ holes);
    int best = -1, score = n*n;
    for (int i = 0; i < tail; ++i) {
        int s = queue[i];
        int count = std::popcount(unsigned(s));
        if (count < required) break;
        bool independent = true;
        bits(s, [&](int v) {
            int from = edges[v] & s;
            if (!from) return;
            independent = false;
            if (count <= required) return;
            int to = edges[v] & ~s;
            if (!to) return;
            bits(from, [&](int a) {
                bits(to, [&](int b) {
                    put(s ^ (1 << v) ^ (1 << a) ^ (1 << b));
                });
            });
        });
        if (!independent) continue;
        int twice = 0, mask = 0;
        bits(s, [&](int v) {
            int sub = optional[v] & s;
            if (sub) mask |= 1 << v;
            twice += std::popcount(unsigned(sub));
        });
        if (twice == 0) return 0;
        if (twice < score) {
            score = twice;
            best = mask;
        }
    }
    return best;
}

void check() {
    if (distant) ++separated;
    else if (holes == 1) ++single;
    else ++paired;
    int mask = blockers();
    assert(mask >= 0);
    if (mask == 0) return;
    Graph saved = optional;
    bits(mask, [&](int i) {
        bits(optional[i] & mask & ~((2 << i) - 1), [&](int j) {
            // First blocking chord. Earlier candidates stay forbidden.
            optional[i] ^= 1 << j;
            optional[j] ^= 1 << i;
            edges[i] |= 1 << j;
            edges[j] |= 1 << i;
            check();
            edges[i] ^= 1 << j;
            edges[j] ^= 1 << i;
        });
    });
    optional = saved;
}
// A rooted tree is the multiset of its rooted child trees, sorted by ID.
std::vector<std::vector<int>> children;
std::vector<int> sizes;
std::array<std::vector<int>, limit + 1> by_size;

void forests(std::vector<int>& ids, int rem, int lower) {
    if (rem == 0) {
        by_size[n].push_back(int(sizes.size()));
        children.push_back(ids);
        sizes.push_back(n);
        return;
    }
    for (int i = lower; i < int(sizes.size()) && sizes[i] <= rem; ++i) {
        ids.push_back(i);
        forests(ids, rem - sizes[i], i);
        ids.pop_back();
    }
}

int emit(int id, int v, int ancestors) {
    int u = v + 1;
    for (int child : children[id]) {
        edges[v] |= 1 << u;
        edges[u] |= 1 << v;
        optional[u] |= ancestors;
        bits(ancestors, [&](int h) { optional[h] |= 1 << u; });
        u = emit(child, u, ancestors | (1 << v));
    }
    return u;
}
}  // namespace

int main() {
    std::vector<int> ids;
    for (n = 1; n <= limit; ++n) {
        forests(ids, n - 1, 0);
        if (n == 1) continue;
        full = (1 << n) - 1;
        single = paired = separated = 0;
        for (int id : by_size[n]) {
            edges.fill(0);
            optional.fill(0);
            int next = emit(id, 0, 0);
            assert(next == n);
            distant = false;
            holes = 1;
            check();
            int v = 1, prev = -1;
            for (int child : children[id]) {
                if (prev != child) {
                    assert(edges[0] & (1 << v));
                    holes = 1 | (1 << v);
                    check();
                }
                prev = child;
                v += sizes[child];
            }
            assert(v == n);
            if (n <= separated_limit) {
                distant = true;
                bits(full & ~1 & ~edges[0], [&](int z) {
                    holes = 1 | (1 << z);
                    assert(optional[0] & (1 << z));
                    optional[0] ^= 1 << z;
                    optional[z] ^= 1;
                    check();
                    optional[0] ^= 1 << z;
                    optional[z] ^= 1;
                });
            }
        }
        std::cout << n << ' ' << by_size[n].size() << ' '
                  << single << ' ' << paired << ' ';
        if (n <= separated_limit) std::cout << separated;
        else std::cout << '-';
        std::cout << std::endl;
    }
}
