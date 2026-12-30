// 全ての非空穴集合について、残数を駒数の昇順に求める。
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>

using Count = std::uint64_t;
int main() {
    for (unsigned n = 2; n <= 7; ++n) {
        unsigned full = (1u << n) - 1;
        unsigned m = n * (n - 1) / 2;
        Count graphs = 0, pairs = 0, tight = 0, even = 0, nonedge = 0;
        Count more = 0, bad = 0, stronger = 0, exact = 0, strict = 0;
        std::array<unsigned, 128> order{};
        unsigned size = 0;
        for (int k = 1; k < static_cast<int>(n); ++k)
            for (unsigned s = 1; s < full; ++s)
                if (std::popcount(s) == k) order[size++] = s;
        assert(size == full - 1);
        for (unsigned graph = 0; graph < (1u << m); ++graph) {
            std::array<unsigned, 128> adj{};
            unsigned e = 0;
            for (unsigned u = 1; u <= full; u *= 2)
                for (unsigned v = 1; v < u; v *= 2, ++e)
                    if (graph & (1u << e)) {
                        adj[u] |= v;
                        adj[v] |= u;
                    }
            assert(e == m);
            unsigned seen = 1, queue = 1;
            while (queue) {
                unsigned u = queue & -queue;
                queue ^= u;
                queue |= adj[u] & ~seen;
                seen |= adj[u];
            }
            if (seen != full) continue;
            ++graphs;
            int alpha = 0;
            std::array<int, 128> score{}, occupied{};
            for (unsigned i = 0; i < size; ++i) {
                unsigned s = order[i];
                unsigned u = s & -s;
                if (s != u) adj[s] = adj[u] | adj[s ^ u];
                occupied[s] = std::max(occupied[s ^ u], 1 + occupied[s & ~adj[u] & ~u]);
                if (!(adj[s] & s)) {
                    score[s] = std::popcount(s);
                    alpha = std::max(alpha, score[s]);
                    continue;
                }
                for (unsigned middle = s; middle; middle &= middle-1) {
                    unsigned b = middle & -middle;
                    unsigned from = adj[b] & s, to = adj[b] & ~s;
                    for (unsigned src = from; src; src &= src-1)
                        for (unsigned dst = to; dst; dst &= dst-1) {
                            unsigned t = s ^ b ^ (src & -src) ^ (dst & -dst);
                            // t は数値順では s より大きいこともある。
                            assert(std::popcount(t) + 1 == std::popcount(s));
                            score[s] = std::max(score[s], score[t]);
                        }
                }
                assert(score[s] > 0);
            }
            for (unsigned x = 1; x <= full; ++x) {
                int k = std::popcount(x);
                int lhs = 2 * score[full ^ x];
                if (k >= 2) {
                    int target = occupied[full ^ x];
                    stronger += lhs < target;
                    exact += lhs == target && x != full;
                    strict += (target + 1) / 2 > std::max(0, (alpha - k + 2) / 2);
                }
                if (k == 2) {
                    ++pairs;
                    assert(lhs >= alpha - 1);
                    tight += lhs == alpha - 1;
                    even += alpha % 2 == 0 && lhs == alpha;
                    nonedge += lhs == alpha - 1 && !(adj[x & -x] & x);
                }
                if (k >= 3) {
                    ++more;
                    bad += lhs < alpha - k + 1;
                }
            }
        }
        std::cout << n << ' ' << graphs << ' ' << pairs << ' ' << tight << ' '
                  << even << ' ' << nonedge << ' ' << more << ' ' << bad << ' '
                  << stronger << ' ' << exact << ' ' << strict << std::endl;
    }
}
