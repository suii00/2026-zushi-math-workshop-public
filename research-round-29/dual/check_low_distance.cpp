// Enumerate ordinary jumps on a connected board with one marked vertex.
// The score is truncated above the threshold; no structural filter on contacts.
#include <algorithm>
#include <bit>
#include <cassert>
#include <iostream>
#include <string>
#ifdef NDEBUG
#error Keep assertions enabled
#endif

namespace {
constexpr int limit = 11;

struct Board {
    unsigned adj[limit]{};
    int known[1 << limit]{};
    unsigned full = 0;

    void join(int a, int b) {
        adj[a] |= 1U << b;
        adj[b] |= 1U << a;
    }

    int alpha(unsigned set) const {
        if (!set) return 0;
        const auto v = std::countr_zero(set);
        const auto rest = set & (set - 1);
        return std::max(alpha(rest), 1 + alpha(rest & ~adj[v]));
    }

    int best(unsigned pegs, int cap) {
        if (known[pegs] >= 0) return known[pegs];
        int score = -1;
        for (unsigned m = pegs; m; m &= m - 1) {
            const unsigned middle = m & -m;
            const unsigned neighbours = adj[std::countr_zero(m)];
            for (unsigned a = pegs & neighbours; a; a &= a - 1) {
                for (unsigned b = neighbours & (full ^ pegs); b; b &= b - 1) {
                    const auto next = pegs ^ middle ^ (a & -a) ^ (b & -b);
                    score = std::max(score, best(next, cap));
                    if (score >= cap) return known[pegs] = cap;
                }
            }
        }
        if (score < 0) score = std::popcount(pegs);
        return known[pegs] = std::min(cap, score);
    }

    int distance(int i, int j) const {
        unsigned seen = 1U << i;
        for (int d = 0; d < limit; ++d) {
            if ((seen >> j) & 1U) return d;
            const auto prev = seen;
            for (unsigned m = prev; m; m &= m - 1)
                seen |= adj[std::countr_zero(m)];
        }
        assert(false);
        return -1;
    }

    void check_shape(int point, bool star) const {
        unsigned tips = 0, core = 0;
        for (unsigned s = adj[point]; s; s &= s - 1) {
            if (std::popcount(adj[std::countr_zero(s)]) == 1) ++tips;
            else core |= s & -s;
        }
        assert((tips == 1 || tips == 2) && std::popcount(core) == 1);
        assert(std::popcount(adj[std::countr_zero(core)]) == (star ? 3 : 2));
    }
};
} // namespace

int main() {
    int n, inputs = 0, tested = 0, positive = 0, pairs[3]{};
    std::string code;
    while (std::cin >> n >> code) {
        ++inputs;
        assert(n >= 2 && n <= 8 && code.size() % 2 == 0);
        Board b;
        for (size_t i = 0; i < code.size(); i += 2) {
            const int x = code[i] - 'a', y = code[i+1] - 'a';
            assert(x >= 0 && x < n && y >= 0 && y < n && x != y);
            b.join(x, y);
        }
        const unsigned all = (1U << n) - 1;
        const int a = b.alpha(all);
        const int t = 1 + a % 2;
        const int cap = (a + t + 1) / 2;
        const int size = n + 1 + t;
        b.full = (1U << size) - 1;
        for (unsigned contacts = 1; contacts <= all; ++contacts) {
            ++tested;
            b.adj[n] = contacts;
            for (int i = 0; i < n; ++i)
                b.adj[i] = (b.adj[i] & all) | (((contacts >> i) & 1U) << n);
            for (int i = 1; i <= t; ++i) b.join(n, n+i);
            std::fill(b.known, b.known + b.full + 1, -1);
            if (b.best(b.full ^ (1U << n), cap) == cap) continue;
            ++positive;
            assert(b.alpha(b.full) == a + t);
            assert(b.best(b.full ^ (1U << n), cap) == cap - 1);
            b.check_shape(n, size == 5);
            int others = 0;
            for (int j = 0; j < size; ++j) if (j != n) {
                if (b.best(b.full ^ (1U << j), cap) == cap) continue;
                ++others;
                b.check_shape(j, false);
                assert(b.distance(n, j) == 3 && size == 4 + 2*t);
                assert(std::popcount(b.adj[j]) == t+1);
                ++pairs[t];
            }
            assert(others <= 1);
        }
    }
    assert(inputs == 12112);
    std::cout << "inputs " << inputs << " boards " << tested
              << " marked low " << positive << " ordered pairs by leaf count "
              << pairs[1] << ' ' << pairs[2] << '\n';
}
