// Check the central five vertices for the path relations computed in Python.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error "Assertions required"
#endif

namespace {
using Pair = std::pair<int, int>;
const std::vector<std::string> lower = {"", "D", "U", "UC", "UL", "UCU"};
const std::vector<std::string> upper = {"D", "U", "UC"};
constexpr int full = 31, count = 6 * 6 * 6 * 6 * 6;
constexpr int root = 1, left = 4, right = 16;
constexpr std::array<int, 6> ports = {root, 1, 2, 4, 8, 16};

struct Alphabet {
    std::vector<std::string> words{""};
    std::vector<int> tail{0};

    int size() const { return int(words.size()); }
    int index(const std::string& word) const {
        auto it = std::find(words.begin(), words.end(), word);
        assert(it != words.end());
        return int(it - words.begin());
    }
    explicit Alphabet(const std::vector<std::string>& input) {
        for (const auto& w : input)
            for (size_t j = 0; j < w.size(); ++j)
                if (std::find(words.begin(), words.end(), w.substr(j)) == words.end())
                    words.push_back(w.substr(j));
        for (int j = 1; j < size(); ++j)
            tail.push_back(index(words[j].substr(1)));
    }
};
const Alphabet above(upper), below(lower);
std::array<int, 32> graph{};
std::array<int, 6> stride{};
int radix, opening, closing, goal;
std::vector<signed char> memo;

char dual(char c) {
    if (c == 'D') return 'L';
    if (c == 'U') return 'C';
    if (c == 'C') return 'U';
    assert(c == 'L');
    return 'D';
}

bool solve(int s, int code);

bool search(int s, int code) {
    if (!code) return s < full && std::popcount(unsigned(s)) >= goal;
    // Simultaneous U+D or L+C. The named group consumes one letter.
    auto joint = [&](int i, char letter, int next) {
        int d = code / stride[i] % below.size();
        return d && (s & ports[i]) && below.words[d][0] == letter &&
               solve(s ^ ports[i], next + stride[i] * (below.tail[d] - d));
    };
    int u = code % above.size();
    if (u && above.words[u][0] == 'U' && joint(1, 'D', code + above.tail[u] - u))
        return true;
    int phase = code / radix;
    if (phase == 2) {
        if (opening == 0 && (s & left)) {
            if (joint(3, 'C', code - radix)) return true;
            for (int a = graph[left] & ~s; a; a &= a - 1)
                if (solve(s ^ left ^ (a & -a), code - radix)) return true;
        }
        if (opening == 1 && !(s & left) && solve(s | left, code - radix)) return true;
    }
    if (phase == 1) {
        if (closing == 2 && solve(s, code - radix)) return true;
        if (closing == 0 && (s & right) && solve(s ^ right, code - radix)) return true;
        if (closing == 1 && (s & right)) {
            if (joint(5, 'D', code - radix)) return true;
            for (int a = graph[right] & s; a; a &= a - 1)
                if (solve(s ^ right ^ (a & -a), code - radix)) return true;
        }
    }
    for (int i = 0; i <= 5; ++i) {
        const auto& alphabet = i ? below : above;
        int v = code / stride[i] % alphabet.size();
        if (!v) continue;
        int p = ports[i], next = code + (alphabet.tail[v] - v) * stride[i];
        char c = alphabet.words[v][0];
        if (i) c = dual(c);
        if (c == 'C') {
            if (!(s & p) && solve(s | p, next)) return true;
        } else if (s & p) {
            if (c == 'D') {
                if (solve(s ^ p, next)) return true;
            } else {
                assert(c == 'U' || c == 'L');
                for (int a = graph[p] & (c == 'U' ? s : ~s); a; a &= a - 1)
                    if (solve(s ^ p ^ (a & -a), next)) return true;
            }
        }
    }
    for (int t = s; t; t &= t - 1) {
        int v = t & -t;
        for (int a = graph[v] & s; a; a &= a - 1)
            for (int b = graph[v] & ~s; b; b &= b - 1)
                if (solve(s ^ v ^ (a & -a) ^ (b & -b), code)) return true;
    }
    return false;
}

bool solve(int s, int code) {
    assert(0 <= s && s <= full && 0 <= code && code < 3 * radix);
    auto& entry = memo.at(32 * code + s);
    if (entry < 0) entry = search(s, code);
    return entry;
}

std::vector<std::vector<Pair>> options;
std::array<int, 5> target{};
std::array<int, count> valid{}, extra{}, reverse_code{};
std::array<std::array<int, 64>, 64> covered{};
int all, groups;

int number(int limit) {
    int x = -1;
    assert(std::cin >> x);
    assert(0 <= x && x < limit);
    return x;
}

void read_data() {
    groups = number(12);
    int special = number(7), matrices = number(15);
    assert(groups == 11 && special == 6 && matrices == 14);
    options.resize(groups + special);
    for (auto& group : options) {
        int n = number(37);
        assert(n > 0);
        for (int h = 0; h < n; ++h) group.push_back({number(6), number(6)});
    }
    all = (1 << matrices) - 1;
    for (int h = 0; h < matrices; ++h) {
        // Row (i,k) and column (m,j) give trial letters (i,m) and (j,k).
        std::array<int, 6> rows{};
        for (auto& r : rows) r = number(64);
        for (int a = 0; a < 64; ++a) for (int b = 0; b < 64; ++b) {
            for (int x = 0; x < 6; ++x) if (a & (1 << x))
                for (int y = 0; y < 6; ++y) if (b & (1 << y)) {
                    int i = x / 3, m = x % 3, j = y / 3, k = y % 3;
                    if (rows[3 * i + k] & (1 << (2 * m + j)))
                        covered[a][b] |= 1 << h;
                }
        }
    }
}

int collect(int i, int a, int b, int found) {
    if (i == 5) {
        int c = reverse_code[b];
        // Nonempty in both trials, at least two pegs in one of them.
        return found | covered[extra[a]][valid[c]] | covered[valid[a]][extra[c]];
    }
    for (auto [x, y] : options[target[i]]) {
        found = collect(i + 1, 6 * a + x, 6 * b + y, found);
        if (found == all) break;
    }
    return found;
}

void check_path(bool triangle, const std::string& top) {
    graph.fill(0);
    auto edge = [](int a, int b) { graph[a] |= b; graph[b] |= a; };
    edge(1, 2);
    edge(1, 8);
    edge(2, left);
    edge(triangle ? 2 : 8, right);
    if (triangle) edge(2, 8);
    valid.fill(0);
    extra.fill(0);
    for (int variant = 0; variant < 12; ++variant) {
        opening = variant / 6;
        closing = variant / 2 % 3;
        goal = 1 + variant % 2;
        memo.assign(32 * 3 * radix, -1);
        for (int k = 0; k < count; ++k) {
            int code = above.index(top) + 2 * radix, n = k;
            std::array<int, 6> digits{};
            for (int j = 5; j >= 1; --j) {
                digits[j] = n % 6;
                n /= 6;
                code += stride[j] * below.index(lower[digits[j]]);
            }
            if (solve(full, code)) (goal == 1 ? valid : extra)[k] |= 1 << (opening * 3 + closing);
            // The second traversal exchanges the leaves, and on a path their neighbours.
            std::swap(digits[3], digits[5]);
            if (!triangle) std::swap(digits[2], digits[4]);
            int r = 0;
            for (int j = 1; j <= 5; ++j) r = 6 * r + digits[j];
            reverse_code[k] = r;
        }
    }
    for (int k = 0; k < count; ++k) assert(reverse_code[reverse_code[k]] == k);
    int total = 1;
    for (int j = 0; j < 5; ++j) total *= groups;
    for (int k = 0; k < total; ++k) {
        int n = k;
        for (int& i : target) {
            i = n % groups;
            n /= groups;
        }
        assert(collect(0, 0, 0, 0) == all);
    }
    std::cout << (triangle ? "triangle " : "path ") << top << ' ' << total << std::endl;
}

bool collect_short(int i, int a, int b) {
    if (i == 5) return valid[a] + valid[b] >= 3;  // Each term is capped at two.
    for (auto [x, y] : options[target[i]])
        if (collect_short(i + 1, 6 * a + x, 6 * b + y)) return true;
    return false;
}

bool contains(int i, Pair pair) {
    const auto& row = options[target[i]];
    return std::find(row.begin(), row.end(), pair) != row.end();
}

void check_short(int type, const std::string& top) {
    graph.fill(0);
    auto edge = [](int a, int b) { graph[1 << a] |= 1 << b; graph[1 << b] |= 1 << a; };
    if (type == 0) {
        for (int j = 0; j < 5; ++j) edge(j, (j + 1) % 5);
    } else {
        int center = type == 1 ? 0 : 1;
        edge(0, 1);
        edge(1, 2);
        edge(2, 0);
        edge(center, 3);
        edge(3, 4);
        edge(4, center);
    }
    valid.fill(0);
    for (goal = 1; goal <= 2; ++goal) {
        memo.assign(32 * radix, -1);
        for (int k = 0; k < count; ++k) {
            // No path letters here: the phase is zero throughout.
            int code = above.index(top), n = k;
            for (int j = 5; j >= 1; --j) {
                code += stride[j] * below.index(lower[n % 6]);
                n /= 6;
            }
            if (solve(full, code)) valid[k] = goal;
        }
    }
    int total = 0, exceptions = 0;
    for (int spec = groups; spec < int(options.size()); ++spec)
        for (int pos = 0; pos < 5; ++pos)
            for (int k = 0; k < groups * groups * groups * groups; ++k) {
                int n = k;
                for (int j = 0; j < 5; ++j) {
                    if (j == pos) target[j] = spec;
                    else {
                        target[j] = n % groups;
                        n /= groups;
                    }
                }
                ++total;
                if (collect_short(0, 0, 0)) continue;
                // One isolated peg in the first trial; see Seventeen.md.
                assert(type == 1 && top == "U" && pos == 0);
                assert(contains(0, {4, 5}));  // UL, UCU
                for (int j = 1; j < 5; ++j) assert(contains(j, {4, 4}));
                ++exceptions;
            }
    std::cout << "short " << type << ' ' << top << ' ' << total << ' ' << exceptions << std::endl;
}
}

int main() {
    read_data();
    radix = 1;
    for (int j = 0; j <= 5; ++j) {
        stride[j] = radix;
        radix *= (j ? below : above).size();
    }
    assert(radix > 0 && radix < 1000000);
    for (bool triangle : {false, true})
        for (const auto& top : upper) check_path(triangle, top);
    for (int type = 0; type < 3; ++type)
        for (const auto& top : upper) check_short(type, top);
}
