// A seven-vertex component, two or three exits, and the words D, U, UC.
#include <array>
#include <bit>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>

namespace {
using std::array;
using std::vector;

constexpr int entry = 64, full = 127;
array<int, 128> graph{};
array<int, 3> exit_at{};
array<int, 2 * 128 * 1000> memo{};
int instance = 0;

// Digit 0,...,9 denotes D, U, UC, UD, UL, DC, DD, C, L, empty.
constexpr char first[] = "DUUUUDDCL";
constexpr int tail[] = {9, 9, 7, 0, 8, 7, 0, 9, 9};
constexpr int place[] = {100, 10, 1};
bool solve(int occupied, int refill, int words);

bool search(int occupied, int refill, int words) {
    // Consume the first letter from any one child. It acts at its
    // attachment point in this component by D->L, U->C, C->U, L->D.
    for (int i = 0; i < 3; ++i) {
        const int v = exit_at[i], digit = (words / place[i]) % 10;
        if (digit == 9) continue;
        const int rest = words + (tail[digit] - digit) * place[i];
        if (!(occupied & v)) {
            if (first[digit] == 'U' && solve(occupied | v, refill, rest)) return true;
        } else if (first[digit] == 'L') {
            if (solve(occupied ^ v, refill, rest)) return true;
        } else if (first[digit] != 'U') {
            const int allowed = (first[digit] == 'D' ? ~occupied : occupied);
            for (int w = graph[v] & allowed; w; w &= w - 1)
                if (solve(occupied ^ v ^ (w & -w), refill, rest)) return true;
        }
    }
    if (refill && !(occupied & entry) && solve(occupied | entry, 0, words)) return true;
    bool independent = true;
    for (int b = occupied; b; b &= b - 1) {
        const int v = b & -b;
        for (int a = graph[v] & occupied; a; a &= a - 1) {
            independent = false;
            for (int c = graph[v] & ~occupied; c; c &= c - 1)
                if (solve(occupied ^ v ^ (a & -a) ^ (c & -c), refill, words)) return true;
        }
    }
    return independent && !refill && words == 999 && std::popcount(unsigned(occupied)) >= 2;
}

bool solve(int occupied, int refill, int words) {
    assert(0 <= occupied && occupied <= full && 0 <= refill && refill <= 1);
    assert(0 <= words && words <= 999);
    int& out = memo[(occupied + 128 * refill) * 1000 + words];
    if (out == instance) return true;
    if (out == -instance) return false;
    const bool yes = search(occupied, refill, words);
    out = yes ? instance : -instance;
    return yes;
}

bool top(int i, int words) {
    if (i == 0) return solve(full ^ entry, 0, words);
    for (int v = graph[entry]; v; v &= v - 1)
        if (solve(full ^ entry ^ (v & -v), i - 1, words)) return true;
    return false;
}

vector<int> read_words(int arity) {
    int n;
    if (!(std::cin >> n) || n <= 0 || n > 343) std::abort();
    vector<int> result(n);
    for (int& w : result) {
        if (!(std::cin >> w) || w < 0 || w > 999) std::abort();
        for (int i = 0; i < 3; ++i) {
            const int digit = (w / place[i]) % 10;
            if (i < arity ? digit > 6 : digit != 9) std::abort();
        }
    }
    return result;
}

void check(int i, const vector<int>& words) {
    for (int w : words) assert(top(i, w));
}
}  // namespace

int main() {
    const auto pairs = read_words(2), common = read_words(3);
    const auto option = read_words(3), alternative = read_words(3);
    int two = 0, distinct = 0, repeated = 0;
    array<int, 3> fallback{};
    for (int board = 0; board < 4109; ++board) {
        for (int v = 1; v <= entry; v *= 2)
            if (!(std::cin >> graph[v])) return 2;
        for (int v = 1; v <= entry; v *= 2) {
            assert(0 <= graph[v] && graph[v] <= full && !(graph[v] & v));
            for (int w = 1; w <= entry; w *= 2)
                assert(bool(graph[v] & w) == bool(graph[w] & v));
        }
        for (int a = 1; a < entry; a *= 2) for (int b = 2*a; b < entry; b *= 2) {
            exit_at = {a, b, 1};  // The last word is empty.
            ++instance;
            ++two;
            for (int i = 0; i < 3; ++i) check(i, pairs);
        }
        for (int a = 1; a < entry; a *= 2) for (int b = a; b < entry; b *= 2)
            for (int c = 1; c < entry; c *= 2) {
                if (a == b ? c == a : c <= b) continue;
                exit_at = {a, b, c};
                ++instance;
                if (a == b) ++repeated;
                else ++distinct;
                for (int i = 0; i < 3; ++i) {
                    check(i, common);
                    bool ok = true;
                    for (int w : option) ok &= top(i, w);
                    if (!ok) {
                        ++fallback[i];
                        check(i, alternative);
                    }
                }
            }
    }
    assert(two == 61635 && distinct == 82180 && repeated == 123270);
    std::cout << "two, three distinct, three repeated "
              << two << ' ' << distinct << ' ' << repeated << '\n';
    std::cout << "fallback D U UC " << fallback[0] << ' ' << fallback[1]
              << ' ' << fallback[2] << '\n';
}
