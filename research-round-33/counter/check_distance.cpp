// Check Distance.md by enumerating the independent sets and legal jumps.
// The tree generator uses one or two centroids and unordered rooted branches.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error Assertions are required.
#endif

namespace {
constexpr int limit = 23;
using Set = unsigned;
constexpr Set bit(int i) { return 1U << i; }
constexpr Set low(Set s) { return s & -s; }
constexpr int idx(Set s) { return std::countr_zero(s); }
constexpr int size(Set s) { return std::popcount(s); }

struct Tree {
    int n;
    Set full;
    std::array<Set, limit> adj{};

    explicit Tree(int order) : n(order), full(bit(n)-1) {
        assert(2 <= n && n <= limit);
    }
    void add(int i, int j) {
        assert(0 <= i && i < n && 0 <= j && j < n && i != j);
        assert(!(adj[i] & bit(j)));
        adj[i] |= bit(j);
        adj[j] |= bit(i);
    }
    Set neighbors(Set a) const {
        Set out = 0;
        for (; a; a-=low(a)) out |= adj[idx(a)];
        return out;
    }
    Set component(Set s) const {
        Set p = low(s);
        while (Set extra = neighbors(p) & s & ~p) p |= extra;
        return p;
    }
};

struct Game {
    const Tree& g;
    int alpha = 0, delta = -1;
    Set kernel = 0, residual = 0;
    std::vector<signed char> memo;

    // I is independent. U is the union of the neighborhoods of I.
    void sets(Set left, Set I, Set U) {
        if (!left) {
            alpha = std::max(alpha, size(I));
            int value = size(I) - size(U);
            if (value > delta) {
                delta = value;
                kernel = I;
            } else if (value == delta) kernel &= I;
            return;
        }
        Set x = low(left), N = g.adj[idx(x)];
        sets(left ^ x, I, U);
        sets((left ^ x) & ~N, I | x, U | N);
    }
    explicit Game(const Tree& graph) : g(graph), memo(g.full+1, -1) {
        assert(g.component(g.full) == g.full);
        sets(g.full, 0, 0);
        residual = g.full & ~(kernel | g.neighbors(kernel));
    }

    // P is the occupied set. Every jump decreases its size by one.
    int play(Set p) {
        if (memo[p] >= 0) return memo[p];
        int best = -1;
        for (Set y=p; y; y-=low(y)) {
            Set N = g.adj[idx(y)];
            for (Set x=N & p; x; x-=low(x))
                for (Set z=N & ~p; z; z-=low(z))
                    best = std::max(best, play(p ^ low(x) ^ low(y) ^ low(z)));
        }
        if (best < 0) {
            assert(!(g.neighbors(p) & p));
            best = size(p);
        }
        memo[p] = static_cast<signed char>(best);
        return best;
    }
};

void family(int k, int r) {
    Tree g(3*k+2+r);
    for (int i=0; i<=2*k; ++i) g.add(i, i+1);
    int next = 2*k+2;
    for (int i=2; i<=k; ++i) if (i != k-1) g.add(2*i, next++);
    for (int i=0; i<2+r; ++i) g.add(2*k+1, next++);
    assert(next == g.n);
    Game game(g);
    assert(game.alpha == 2*k+r && game.delta == k-2+r);
    assert(game.residual == bit(4)-1);
    int f = game.play(g.full ^ bit(0));
    int t = game.play(g.full ^ bit(0) ^ bit(2));
    int u = game.play(g.full ^ bit(0) ^ bit(1));
    assert(f == k+1+r && t == k+r && u == 2*k+r);
    std::cout << "path " << k << ' ' << r << ' ' << g.n << ' ' << game.alpha << ' '
              << game.delta << ' ' << f << ' ' << t << ' ' << u << ' '
              << game.alpha + game.delta - 1 - f - t << '\n';
}

struct Table {
    std::uint64_t trees = 0, pairs = 0, tight = 0;

    void check(const Tree& g) {
        ++trees;
        Game game(g);
        Set remaining = game.residual;
        while (remaining) {
            Set c = g.component(remaining);
            remaining ^= c;
            for (Set x=c; x; x-=low(x)) for (Set y=c ^ low(x); y; y-=low(y)) {
                ++pairs;
                Set p = g.full ^ low(x);
                int total = game.play(p) + game.play(p ^ low(y));
                assert(total >= game.alpha + game.delta - 1);
                tight += total == game.alpha + game.delta - 1;
            }
        }
    }
};

struct Generator {
    // The sole rooted tree of size one has index zero.
    std::vector<std::vector<int>> children{{}};
    std::vector<int> order{1};

    // Nonincreasing child indices encode a multiset without duplicates.
    template<class Visit>
    void fill(int remaining, int last, std::vector<int>& row, Visit& visit) {
        if (!remaining) {
            visit(row);
            return;
        }
        for (int i=last; i>=0; --i) if (order[i] <= remaining) {
            row.push_back(i);
            fill(remaining-order[i], i, row, visit);
            row.pop_back();
        }
    }

    void attach(Tree& g, int& next, int parent, int i) const {
        int vertex = next++;
        g.add(parent, vertex);
        for (int child : children[i]) attach(g, next, vertex, child);
    }

    void run() {
        std::vector<int> row;
        for (int n=2; n<=16; ++n) {
            if (n >= 4 && n%2 == 0) {
                auto add = [&](const std::vector<int>& parts) {
                    children.push_back(parts);
                    order.push_back(n/2);
                };
                fill(n/2-1, static_cast<int>(children.size())-1, row, add);
            }
            Table table;
            auto check = [&](const std::vector<int>& parts) {
                // If there are two centroids, choose the lexicographically
                // smaller list on the side of the root.
                if (2*order[parts.front()] == n) {
                    const auto& other = children[parts.front()];
                    if (std::lexicographical_compare(
                        other.begin(), other.end(), parts.begin()+1, parts.end())) return;
                }
                Tree g(n);
                int next = 1;
                for (int i : parts) attach(g, next, 0, i);
                assert(next == n);
                table.check(g);
            };
            fill(n-1, static_cast<int>(children.size())-1, row, check);
            std::cout << "tree " << n << ' ' << table.trees << ' ' << table.pairs
                      << ' ' << table.tight << '\n';
        }
    }
};
} // namespace

int main() {
    for (int k : {5, 6, 7}) for (int r=0; r<=2; ++r)
        if (3*k+2+r <= limit) family(k, r);
    Generator{}.run();
}
