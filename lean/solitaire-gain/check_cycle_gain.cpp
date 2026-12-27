// A marked unicyclic graph is a path of rooted trees, closed by the marked edge.
// Enumerate up to path reversal. Test optimal terminal sets by reverse play.
#include "cycle_game.hpp"

namespace {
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
