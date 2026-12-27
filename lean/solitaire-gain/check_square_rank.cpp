// G has a marked square 0-1-2-3-0. H lacks only the edge 03.
// Choose a shortest-path forest to the four roots, then the remaining edges.
#include "cycle_game.hpp"
#include <utility>

namespace {
struct Scan {
    int n, rank;
    const Forests& forest;
    Game game{};
    std::array<std::string, 4> code{};
    std::array<int, max_n> root{}, depth{};
    Graph g{};
    std::vector<std::pair<int,int>> choices{}, extra{};
    long long bases = 0, tests = 0, hits = 0;

    void evaluate() {
        ++tests;
        const int h = game.best(g, n);
        auto board = g;
        edge(board, 0, 3);
        const int f = game.best(board, n);
        assert(h <= f+2);
        if (h != f+2) return;
        ++hits;
        std::cout << "hit " << rank << ' ' << n << ' ' << f << ' ' << h;
        for (const auto& s : code) std::cout << ' ' << (s.empty() ? "-" : s);
        for (auto [a,b] : extra) std::cout << ' ' << a << '-' << b;
        std::cout << '\n';
    }

    void extend(int first, int left, bool crosses) {
        if (left == 0) {
            if (crosses) evaluate();
            return;
        }
        for (int i = first; i+left <= int(choices.size()); ++i) {
            auto [a,b] = choices[i];
            edge(g, a, b);
            extra.emplace_back(a,b);
            extend(i+1, left-1, crosses || root[a] != root[b]);
            extra.pop_back();
            g[a] ^= bit(b);
            g[b] ^= bit(a);
        }
    }

    void build() {
        if (std::lexicographical_compare(code.rbegin(), code.rend(),
                                         code.begin(), code.end())) return;
        ++bases;
        g.fill(0);
        for (int i = 1; i < 4; ++i) edge(g, i-1, i);
        int next = 4;
        for (int v = 0; v < 4; ++v) {
            root[v] = v;
            std::vector<int> stack{v};
            for (char token : code[v]) {
                if (token == '(') {
                    edge(g, stack.back(), next);
                    root[next] = v;
                    depth[next] = int(stack.size());
                    stack.push_back(next++);
                } else stack.pop_back();
            }
            assert(stack.size() == 1);
        }
        assert(next == n);
        choices.clear();
        for (int a = 0; a < n; ++a) for (int b = a+1; b < n; ++b) {
            if ((a == 0 && b == 3) || (g[a] & bit(b))) continue;
            if (std::abs(depth[a] - depth[b]) <= 1) choices.emplace_back(a,b);
        }
        extend(0, rank-1, false);
    }

    void enumerate(int i, int left) {
        for (int k = (i == 3 ? left : 0); k <= left; ++k) {
            for (const std::string& s : forest[k]) {
                code[i] = s;
                if (i == 3) build();
                else enumerate(i+1, left-k);
            }
        }
    }
};
} // namespace

int main(int argc, char** argv) {
    assert(argc == 4);
    int rank = std::stoi(argv[1]), lo = std::stoi(argv[2]), hi = std::stoi(argv[3]);
    assert(2 <= rank && rank <= 6 && 4 <= lo && lo <= hi && hi <= max_n);
    const auto f = forests(hi-4);
    for (int n = lo; n <= hi; ++n) {
        Scan scan{n, rank, f};
        scan.enumerate(0, n-4);
        std::cout << "rank " << rank << " n " << n << " forests " << scan.bases
                  << " tested " << scan.tests << " hits " << scan.hits << std::endl;
    }
}
