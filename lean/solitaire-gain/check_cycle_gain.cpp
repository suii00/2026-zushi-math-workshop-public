// A marked unicyclic graph is a path of rooted trees, closed by the marked edge.
// Enumerate up to path reversal. Test optimal terminal sets by reverse play.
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

struct Census {
    int n, k;
    const Forests& forest;
    std::vector<std::string> code;
    long long count = 0, candidates = 0, hits = 0;
    Game game{};

    void test() {
        if (std::lexicographical_compare(code.rbegin(), code.rend(),
                                         code.begin(), code.end())) return;
        ++count;
        // A pendant leaf at a marked endpoint gives a one-jump finish.
        // In a square both opposite vertices must have an extra neighbour.
        if (code.front().ends_with("()") || code.back().ends_with("()")) return;
        if (k == 4 && (code[1].empty() || code[2].empty())) return;
        ++candidates;
        Graph g{};
        for (int v = 1; v < k; ++v) edge(g, v-1, v);
        int id = k;
        for (int v = 0; v < k; ++v) {
            std::array<int, max_n> stack;
            int d = 0;
            stack[0] = v;
            for (char token : code[v]) {
                if (token == '(') {
                    edge(g, stack[d], id);
                    stack[++d] = id++;
                } else --d;
            }
            assert(d == 0);
        }
        assert(id == n);
        int h = game.best(g, n);
        edge(g, 0, k-1);
        int f = game.best(g, n);
        assert(h <= f+2);
        if (h == f+2) {
            ++hits;
            if (hits <= 5) {
                std::cout << "hit " << n << ' ' << k << ' ' << f << ' ' << h;
                for (const auto& s : code) std::cout << ' ' << (s.empty() ? "-" : s);
                std::cout << '\n';
            }
        }
    }

    void enumerate(int pos, int remaining) {
        for (int m = (pos == k-1 ? remaining : 0); m <= remaining; ++m)
            for (const auto& s : forest[m]) {
                code[pos] = s;
                if (pos == k-1) test();
                else enumerate(pos+1, remaining-m);
            }
    }
};
} // namespace

int main(int argc, char** argv) {
    assert(argc == 5);
    int n0 = std::stoi(argv[1]), n1 = std::stoi(argv[2]);
    int k0 = std::stoi(argv[3]), k1 = std::stoi(argv[4]);
    assert(3 <= k0 && k0 <= k1 && k1 <= max_n);
    assert(k0 <= n0 && n0 <= n1 && n1 <= max_n);
    auto forest = forests(n1-k0);
    for (int n = n0; n <= n1; ++n) {
        for (int k = k0; k <= std::min(k1, n); ++k) {
            Census c{n, k, forest, std::vector<std::string>(k)};
            c.enumerate(0, n-k);
            std::cout << "summary " << n << ' ' << k << ' ' << c.count << ' '
                      << c.candidates << ' ' << c.hits << std::endl;
        }
    }
}
