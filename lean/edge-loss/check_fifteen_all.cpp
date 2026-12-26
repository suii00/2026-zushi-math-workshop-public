// C++20. Check all connected rooted simple graphs with at most 15 vertices.
// A terminal mask need only be protected at endpoints of possible DFS chords.
#ifdef NDEBUG
#error "The proof requires active assertions"
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

namespace {
constexpr int limit = 15;
constexpr int capacity = 1 << limit;
using Graph = std::array<int, limit>;
int n, full, target;
Graph edges, optional;
std::uint64_t cases, states;
std::array<int, 3> exceptions{};

template<typename F>
void bits(int mask, F f) {
    while (mask) {
        f(std::countr_zero(unsigned(mask)));
        mask &= mask - 1;
    }
}

int alpha(int mask) {
    if (!mask) return 0;
    int v = std::countr_zero(unsigned(mask));
    int rest = mask ^ (1 << v);
    int take = 1 + alpha(rest & ~edges[v]);
    if (std::popcount(unsigned(rest & edges[v])) <= 1) return take;
    return std::max(take, alpha(rest));
}

std::uint64_t epoch;
std::array<std::uint64_t, capacity> seen, protected_set;
std::array<int, capacity> queue;

// If S contains every endpoint of the optional edges inside an affordable
// terminal, no extension retaining S as an independent set can destroy it.
bool protected_target(int s) {
    for (int t = s; t; t = (t - 1) & s)
        if (protected_set[t] == epoch) return true;
    return protected_set[0] == epoch;
}

bool all_targets(int chosen, int available, int need) {
    if (need == 0) return protected_target(chosen);
    if (std::popcount(unsigned(available)) < need) return true;
    int v = std::countr_zero(unsigned(available));
    available ^= 1 << v;
    return all_targets(chosen | (1 << v), available & ~edges[v], need - 1)
        && all_targets(chosen, available, need);
}

// Return 0 if all extensions satisfy the strict bound. Otherwise return
// a mask inducing a set of optional chords which all failures must meet.
// The sentinel -1 means that no affordable terminal was found at all.
int blockers() {
    ++epoch;
    int tail = 0;
    auto put = [&](int s) {
        if (seen[s] != epoch) {
            seen[s] = epoch;
            queue[tail++] = s;
        }
    };
    put(full);
    int a = alpha(full), best = -1, count = capacity;
    int lo = 0;
    for (int d = 0; a > 0; ++d) {
        int hi = tail;
        // A free C cannot be immediately followed by another C.
        for (int k = lo; k < hi; ++k) put(queue[k] | 1);
        hi = tail;
        for (int k = lo; k < hi; ++k) {
            ++states;
            int s = queue[k];
            bool independent = true;
            bits(s, [&](int v) {
                int left = edges[v] & s, right = edges[v] & ~s;
                if (left) independent = false;
                if (!left || !right) return;
                bits(left, [&](int u) {
                    bits(right, [&](int w) {
                        put(s ^ (1 << u) ^ (1 << v) ^ (1 << w));
                    });
                });
            });
            if (independent) {
                int mark = 0, twice = 0;
                bits(s, [&](int v) {
                    if (optional[v] & s) {
                        mark |= 1 << v;
                        twice += std::popcount(unsigned(optional[v] & s));
                    }
                });
                if (!mark) return 0;  // d + a <= target
                protected_set[mark] = epoch;
                if (twice < count) {
                    count = twice;
                    best = mark;
                }
            }
            if (s & 1) {
                put(s ^ 1);  // D
                bits(edges[0], [&](int v) {
                    put(s ^ 1 ^ (1 << v));  // U or L
                });
            }
        }
        assert(d + a <= target);
        if (d + a == target) {
            if (best < 0 || !all_targets(0, full, a)) return best;
            --a;
        }
        lo = hi;
    }
    return 0;
}

// The DFS labels below give all three expected exceptions. Test equality
// of the entire edge sets, keeping vertex 0 fixed.
void check_exception() {
    Graph g{};
    auto add = [&](int i, int j) {
        g[i] |= 1 << j;
        g[j] |= 1 << i;
    };
    auto square = [&](int i) {
        add(i, i+1); add(i+1, i+2); add(i+2, i+3);
        add(i+3, i+4); add(i+4, i+1);
    };
    if (n == 5) {
        square(0);
        assert(edges == g);
        ++exceptions[0];
        return;
    }
    assert(n == 15);
    square(5);
    square(10);
    if (edges[3] & (1 << 5)) {
        square(0); add(3, 5); add(3, 10);
        assert(edges == g);
        ++exceptions[2];
    } else {
        add(0, 1); add(1, 2); add(1, 3); add(3, 4);
        add(4, 5); add(4, 10);
        assert(edges == g);
        ++exceptions[1];
    }
}

void check() {
    ++cases;
    int mask = blockers();
    if (mask == 0) return;
    if (mask < 0) {
        check_exception();
        mask = full;
    }
    Graph saved = optional;
    bits(mask, [&](int i) {
        bits(optional[i] & mask & ~((2 << i) - 1), [&](int j) {
            // First added blocking chord. Earlier candidates stay forbidden.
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
        full = (1 << n) - 1;
        target = n + (n - 1) / 5;
        cases = states = 0;
        for (int id : by_size[n]) {
            edges.fill(0);
            optional.fill(0);
            int next = emit(id, 0, 0);
            assert(next == n);
            check();
        }
        std::cout << "n=" << n << " trees=" << by_size[n].size()
                  << " cases=" << cases << " states=" << states << '\n';
    }
    assert((exceptions == std::array<int, 3>{1, 1, 1}));
    std::cout << "square5=1 bicyclic15=1 tricyclic15=1\n";
}
