#pragma once

// Shared exact reverse solver and rooted tree generator.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

#ifdef NDEBUG
#error This checker requires assertions
#endif

namespace {
constexpr int max_n = 20;
using Bits = unsigned;
using Graph = std::array<Bits, max_n>;
constexpr Bits bit(int i) { return 1u << i; }

void edge(Graph& g, int u, int v) {
    g[u] |= bit(v);
    g[v] |= bit(u);
}

struct Game {
    Graph adj;
    Bits full;
    std::vector<int> memo;
    int stamp = 0;

    // P is the complement of the proposed terminal set.
    bool reduces(Bits p) {
        if (std::has_single_bit(p)) return true;
        if (memo[p] == stamp) return true;
        if (memo[p] == -stamp) return false;
        for (Bits bs = p; bs; bs &= bs-1) {
            Bits b = bs & -bs, nb = adj[std::countr_zero(b)];
            for (Bits as = nb & p; as; as &= as-1)
                for (Bits cs = nb & ~p; cs; cs &= cs-1)
                    if (reduces(p ^ b ^ (as & -as) ^ (cs & -cs))) {
                        memo[p] = stamp;
                        return true;
                    }
        }
        memo[p] = -stamp;
        return false;
    }

    bool terminal(Bits can, Bits chosen, int need) {
        if (!need) return reduces(full ^ chosen);
        while (std::popcount(can) >= need) {
            int v = std::countr_zero(can);
            can &= can-1;
            if (terminal(can & ~adj[v], chosen | bit(v), need-1)) return true;
        }
        return false;
    }

    int best(const Graph& g, int n) {
        adj = g;
        full = bit(n)-1;
        if (stamp == 0 || stamp == 1000000000) {
            memo.assign(full + 1, 0);
            stamp = 0;
        }
        ++stamp;
        for (int f = n-1; f >= 1; --f)
            if (terminal(full, 0, f)) return f;
        std::abort();
    }
};

using Forests = std::array<std::vector<std::string>, max_n+1>;

// Tree codes consist of a sorted concatenation of child codes in parentheses.
// To make a forest, choose its first tree and a sorted suffix.
Forests forests(int limit) {
    Forests f;
    f[0].push_back("");
    for (int size = 1; size <= limit; ++size) {
        for (int m = 1; m <= size; ++m)
            for (const auto& child : f[m-1]) {
                std::string first = "(" + child + ")";
                for (const auto& suffix : f[size-m])
                    if (suffix.empty() || first <= suffix)
                        f[size].push_back(first + suffix);
            }
    }
    return f;
}
} // namespace
