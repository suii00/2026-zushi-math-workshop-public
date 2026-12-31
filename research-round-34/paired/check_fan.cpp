// Interleave up to four groups of child words on a seven-vertex board.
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
constexpr int entry = 64, full = 127;
constexpr int radix = 12, span = radix * radix * radix * radix;
// 0..7: D, U, UC, UD, UL, DC, DD, UCU. 8..11: CU, C, L, empty.
constexpr char first[] = "DUUUUDDUCCL";
constexpr int tail[] = {11, 11, 9, 0, 10, 9, 0, 8, 1, 11, 11};
std::array<int, 128> graph{};
std::array<int, 4> ports{};
std::array<int, 2 * 128 * span> memo{};
int serial = 0;

bool solve(int state, int refill, int words);

bool search(int state, int refill, int words) {
    for (int power = 1, i = 0; i < 4; ++i, power *= radix) {
        int d = (words / power) % radix;
        if (d == 11) continue;
        int v = ports[i], left = words + (tail[d] - d) * power;
        if (first[d] == 'U') {
            if (!(state & v) && solve(state | v, refill, left)) return true;
        } else if (state & v) {
            if (first[d] == 'L') {
                if (solve(state ^ v, refill, left)) return true;
            } else {
                // D moves the peg at v to a hole. C removes v and a neighbour.
                int options = graph[v] & (first[d] == 'D' ? ~state : state);
                for (int t = options; t; t &= t - 1)
                    if (solve(state ^ v ^ (t & -t), refill, left)) return true;
            }
        }
    }
    if (refill && !(state & entry) && solve(state | entry, 0, words)) return true;
    bool independent = true;
    for (int s = state; s; s &= s - 1) {
        int v = s & -s;
        for (int a = graph[v] & state; a; a &= a - 1) {
            independent = false;
            for (int b = graph[v] & ~state; b; b &= b - 1)
                if (solve(state ^ v ^ (a & -a) ^ (b & -b), refill, words)) return true;
        }
    }
    return independent && words == span - 1 && !refill && std::popcount(unsigned(state)) >= 2;
}

bool solve(int state, int refill, int words) {
    assert(0 <= state && state <= full && 0 <= refill && refill <= 1);
    assert(0 <= words && words < span);
    int& cached = memo[(state + 128 * refill) * span + words];
    if (cached == serial) return true;
    if (cached == -serial) return false;
    bool ok = search(state, refill, words);
    cached = ok ? serial : -serial;
    return ok;
}

bool top(int op, int words) {
    if (op == 0) return solve(full ^ entry, 0, words);
    for (int t = graph[entry]; t; t &= t - 1)
        if (solve(full ^ entry ^ (t & -t), op - 1, words)) return true;
    return false;
}

std::vector<int> read_tests(int arity) {
    int n;
    assert(std::cin >> n);
    assert(1 <= n && n <= 4096);
    std::vector<int> tests;
    for (int j = 0; j < n; ++j) {
        std::string s;
        assert(std::cin >> s);
        assert(int(s.size()) == arity);
        int encoded = 0;
        for (int i = 3; i >= 0; --i) {
            if (i < arity) assert(s[i] >= '0' && s[i] <= '7');
            encoded = radix * encoded + (i < arity ? s[i] - '0' : 11);
        }
        tests.push_back(encoded);
    }
    return tests;
}
} // namespace

int main() {
    std::array<std::vector<int>, 5> tests;
    std::array<int, 5> counts{};
    for (int k = 2; k <= 4; ++k) tests[k] = read_tests(k);
    for (int board = 0; board < 4109; ++board) {
        for (int v = 1; v <= entry; v *= 2) assert(std::cin >> graph[v]);
        for (int v = 1; v <= entry; v *= 2) {
            assert(0 <= graph[v] && graph[v] <= full && !(graph[v] & v));
            for (int w = 1; w <= entry; w *= 2)
                assert(bool(graph[v] & w) == bool(graph[w] & v));
        }
        for (int mask = 1; mask < entry; ++mask) {
            int k = std::popcount(unsigned(mask));
            if (k < 2 || k > 4) continue;
            int i = 0;
            for (int t = mask; t; t &= t - 1) ports[i++] = t & -t;
            ++serial;
            ++counts[k];
            for (int op = 0; op <= 2; ++op)
                for (int word : tests[k]) assert(top(op, word));
        }
    }
    assert(counts[2] == 61635 && counts[3] == 82180 && counts[4] == 61635);
    for (int k = 2; k <= 4; ++k)
        std::cout << "ports, boards with ports, tests " << k << ' ' << counts[k]
                  << ' ' << tests[k].size() << '\n';
}
