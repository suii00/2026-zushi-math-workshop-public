// Compute the words that work on every marked five-cycle or pair of triangles.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>

#ifdef NDEBUG
#error "Assertions required"
#endif

namespace {
const std::vector<std::string> top = {"D", "U", "UC", "UCD", "UCL"};
const std::vector<std::string> lower = {"D", "U", "UL", "UCU", "UD"};
constexpr int parent = 32, entry = 1, inside = 31, full = 63;
std::array<int, 64> graph{};
std::array<int, 6> ports{}, stride{};
std::vector<signed char> memo;
int arity;

// Index 0 denotes the empty suffix in each alphabet.
struct Suffixes {
    std::vector<std::string> words{""};
    std::vector<int> tail;

    int index(const std::string& s) const {
        auto it = std::find(words.begin(), words.end(), s);
        assert(it != words.end());
        return int(it - words.begin());
    }

    explicit Suffixes(const std::vector<std::string>& base) {
        for (const auto& w : base)
            for (size_t i = 0; i < w.size(); ++i) {
                auto s = w.substr(i);
                if (std::find(words.begin(), words.end(), s) == words.end())
                    words.push_back(s);
            }
        tail.push_back(0);
        for (size_t i = 1; i < words.size(); ++i)
            tail.push_back(index(words[i].substr(1)));
    }
};
const Suffixes above(top), below(lower);

char dual(char c) {
    if (c == 'D') return 'L';
    if (c == 'U') return 'C';
    if (c == 'C') return 'U';
    assert(c == 'L');
    return 'D';
}

bool solve(int s, int words);

bool search(int s, int words) {
    if (!words && (s & inside) && (s & inside) != inside) {
        if (!(s & parent)) return true;
        int neighbors = graph[entry] & inside;
        if ((s & entry) && (neighbors & ~s)) return true;
        if (!(s & entry) && std::popcount(unsigned(neighbors & s)) >= 2) return true;
    }
    for (int i = 0; i <= arity; ++i) {
        const auto& suffix = i ? below : above;
        int a = (words / stride[i]) % int(suffix.words.size());
        if (!a) continue;
        int p = ports[i], next = words + (suffix.tail[a] - a) * stride[i];
        char c = suffix.words[a][0];
        if (i) c = dual(c);
        if (c == 'C') {
            if (!(s & p) && solve(s | p, next)) return true;
        } else if (s & p) {
            if (c == 'D') {
                if (solve(s ^ p, next)) return true;
            } else {
                assert(c == 'U' || c == 'L');
                int y = graph[p] & (c == 'U' ? s : ~s);
                for (; y; y &= y - 1)
                    if (solve(s ^ p ^ (y & -y), next)) return true;
            }
        }
    }
    for (int t = s; t; t &= t - 1) {
        int v = t & -t;
        for (int a = graph[v] & s; a; a &= a - 1)
            for (int b = graph[v] & ~s; b; b &= b - 1)
                if (solve(s ^ v ^ (a & -a) ^ (b & -b), words)) return true;
    }
    return false;
}

bool solve(int s, int words) {
    assert(0 <= s && s <= full && words >= 0);
    auto& saved = memo.at(64 * words + s);
    if (saved < 0) saved = search(s, words);
    return saved;
}

void setup(int shape) {
    graph.fill(0);
    auto edge = [](int x, int y) { graph[x] |= y; graph[y] |= x; };
    edge(parent, entry);
    if (!shape) {
        for (int i = 0; i < 5; ++i) edge(1 << i, 1 << ((i + 1) % 5));
    } else {
        int center = shape, other = 3 - shape;
        edge(center, other); edge(center, 4); edge(other, 4);
        edge(center, 8); edge(center, 16); edge(8, 16);
    }
}
} // namespace

int main() {
    for (const auto& w : top) std::cout << w << ' ';
    std::cout << '\n';
    for (const auto& w : lower) std::cout << w << ' ';
    std::cout << '\n';
    ports[0] = parent;
    for (arity = 0; arity <= 5; ++arity) {
        int states = 1, count = 1;
        for (int i = 0; i <= arity; ++i) {
            stride[i] = states;
            states *= int((i ? below : above).words.size());
            if (i) count *= int(lower.size());
        }
        std::vector<std::string> common(top.size(), std::string(count, '1'));
        int cases = 0;
        for (int shape = 0; shape < 3; ++shape) {
            setup(shape);
            for (int mask = 0; mask <= inside; ++mask) {
                if (std::popcount(unsigned(mask)) != arity) continue;
                int j = 0;
                for (int t = mask; t; t &= t - 1) ports[++j] = t & -t;
                ++cases;
                memo.assign(64 * states, -1);
                for (int tuple = 0; tuple < count; ++tuple) {
                    int code = 0, k = tuple;
                    for (int i = arity; i >= 1; --i) {
                        code += stride[i] * below.index(lower[k % lower.size()]);
                        k /= int(lower.size());
                    }
                    for (size_t i = 0; i < top.size(); ++i)
                        if (common[i][tuple] == '1' && !solve(full, code + above.index(top[i])))
                            common[i][tuple] = '0';
                }
            }
        }
        std::cout << arity << ' ' << cases;
        for (const auto& row : common) std::cout << ' ' << row;
        std::cout << '\n';
    }
}
