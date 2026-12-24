// A complete obstruction for one literal query to row nine at input length six.
// Compile with C++20 and run without arguments. All checks use integer arithmetic.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

namespace {
constexpr int n = 6;
constexpr int words = 1 << n;
using Mask = std::uint64_t;
using Vector = std::array<int, words>;
struct Row {
    int start, period;
    std::vector<int> offsets;

    int displacement(int height) const {
        int index = height < start ? height : start + (height - start) % period;
        return offsets[index];
    }
    bool eventual(int value) const {
        return std::find(offsets.begin()+start, offsets.end(), value) != offsets.end();
    }
};
const std::array<Row, 10> certified_rows = {{
    {1, 2, {0, 1, -1}},
    {3, 1, {2, 0, -2, 0}},
    {9, 4, {1, -1, 0, 2, 3, -2, 2, -3, -2, 3, 1, -1, -3}},
    {10, 4, {4, 2, 3, -2, -4, -3, 1, -1, 1, -1, 2, 2, -2, -2}},
    {10, 8, {3, 3, 5, -3, -3, 3, 3, -5, -3, -3, 3, 3, 3, -3, -3, -3, 1, -1}},
    {20, 8, {6, 4, 1, -1, 4, -4, -6, 2, -4, -2, 4, 4, 1, -1, -4, -4, 2, 2, -2, -2, 1, -1, 3, 3, 3, -3, -3, -3}},
    {17, 8, {5, 5, 6, 4, 5, -5, -5, -4, -6, -5, 5, 5, 2, 4, -2, -5, -5, -4, 4, 4, 4, 4, -4, -4, -4}},
    {20, 4, {8, 6, 2, 3, -2, 4, -3, -6, -8, -4, 6, 6, 6, 2, 5, -2, -6, -6, -6, -5, 2, 2, -2, -2}},
    {22, 8, {7, 7, 4, 6, 1, -1, -4, -7, -7, -6, 7, 7, 4, 6, 6, 6, -4, -7, -7, -6, -6, -6, 4, 4, 4, 4, -4, -4, -4, -4}},
    {20, 10, {10, 8, 10, 5, 2, 2, -2, -2, -5, -8, -10, 8, -10, 5, 3, 5, 5, -3, -5, -8, -5, -5, 5, 5, 5, 5, 5, -5, -5, -5}}
}};

int ones(int x) { return std::popcount(static_cast<unsigned>(x)); }
Mask flag(int x) { return Mask{1} << x; }
int literal(int index, int x) {
    if (index < 2) return index;
    return ((x >> ((index - 2) / 2)) & 1) ^ (index % 2);
}

struct Affine {
    int offset = 0;
    std::array<int, n> slope{};
    int at(int x) const {
        int value = offset;
        for (int i = 0; i < n; ++i) if (x & (1 << i)) value += slope[i];
        return value;
    }
};
struct Face {
    int fixed, base;
    Mask members;
};
std::vector<Face> make_faces() {
    std::vector<Face> result;
    for (int fixed = 0; fixed < words; ++fixed) {
        for (int base = fixed;; base = (base - 1) & fixed) {
            Mask members = 0;
            for (int x = 0; x < words; ++x) if ((x & fixed) == base) members |= flag(x);
            result.push_back({fixed, base, members});
            if (base == 0) break;
        }
    }
    assert(result.size() == 729);
    return result;
}

// possible[A] gives the admissible residues where exactly the fixed variables
// in A differ from their values on the face. Test additivity from the zero face.
bool linear_phase(const Vector& possible, int remaining, int assigned, Vector phase) {
    if (!remaining) return true;
    int bit = remaining & -remaining;
    for (int coefficient = 0; coefficient < 5; ++coefficient) {
        bool valid = true;
        for (int subset = assigned;; subset = (subset - 1) & assigned) {
            int next = (phase[subset] + coefficient) % 5;
            phase[subset | bit] = next;
            if (!(possible[subset | bit] & (1 << next))) {
                valid = false;
                break;
            }
            if (subset == 0) break;
        }
        if (valid && linear_phase(possible, remaining ^ bit, assigned | bit, phase)) return true;
    }
    return false;
}

class Search {
    const Row& row;
    const bool inverted;
    std::vector<int> shifts;
    const std::vector<Face>& faces;
    Mask accepted = 0, forced_small = 0;
    Vector difference{}, low{};
    std::int64_t candidates = 0, always_periodic = 0, prefixes = 0, compatible = 0, grouped = 0;
    std::array<int, n> sample{};

    void test_prefix(int low_variables) {
        ++prefixes;
        Mask bad_low = 0;
        for (int x = 0; x < words; ++x) {
            if ((row.displacement(low[x]) == difference[x]) != bool(accepted & flag(x)))
                bad_low |= flag(x);
        }
        if (32 % row.period == 0) {
            // These rows see no high digits in the periodic range. The two
            // complete truth tables leave only the choice of the zero face.
            Mask bad_high = 0;
            for (int x = 0; x < words; ++x)
                if ((row.displacement(32+low[x]) == difference[x]) != bool(accepted & flag(x)))
                    bad_high |= flag(x);
            if (!bad_high) {
                std::cerr << "Empty face can realize the requested truth table\n";
                std::exit(1);
            }
            for (const Face& face : faces) {
                if ((bad_high & ~face.members) || (bad_low & face.members)) continue;
                if (ones(face.fixed | low_variables) < n - 1) continue;
                std::cerr << "Nonempty face can realize the requested truth table\n";
                std::exit(1);
            }
            return;
        }
        for (const Face& face : faces) {
            if ((forced_small & ~face.members) || (bad_low & face.members)) continue;
            if (ones(face.fixed | low_variables) < n - 1) continue;
            ++compatible;
            Vector possible;
            possible.fill(31);
            possible[0] = 1;
            bool valid = true;
            for (int x = 0; x < words; ++x) {
                if (face.members & flag(x)) continue;
                int entry = (x ^ face.base) & face.fixed;
                int allowed = 0;
                for (int r = 0; r < 5; ++r) {
                    // Adding 160 preserves the period and exceeds the preperiod.
                    int d = row.displacement(160 + 32 * r + low[x]);
                    if ((d == difference[x]) == bool(accepted & flag(x))) allowed |= 1 << r;
                }
                possible[entry] &= allowed;
                if (!possible[entry]) {
                    valid = false;
                    break;
                }
            }
            if (!valid) continue;
            ++grouped;
            if (linear_phase(possible, face.fixed, 0, {})) {
                std::cerr << "A compatible six-input projection needs further checking\n";
                std::exit(1);
            }
        }
    }

    // If c-b=H, a chosen low digit of b forces the matching digit of c to
    // be the parity of H+b_digit. After removing them, recurse on the carry.
    void extend_prefix(const Affine& carry, int j, int variables) {
        if (j == 5) {
            test_prefix(variables);
            return;
        }
        for (int b_digit = 0; b_digit < 2 + 2*n; ++b_digit) {
            Affine next = carry;
            next.offset += literal(b_digit, 0);
            int new_variables = variables;
            if (b_digit >= 2) {
                const int i = (b_digit-2)/2;
                next.slope[i] += (b_digit % 2 ? -1 : 1);
                new_variables |= 1 << i;
            }
            int odd_count = 0, index = 0;
            for (int i = 0; i < n; ++i) if (next.slope[i] % 2 != 0) {
                ++odd_count;
                index = i;
            }
            if (odd_count > 1) continue;
            const int parity = (next.offset % 2 + 2) % 2;
            next.offset = (next.offset - parity)/2;
            if (odd_count) next.slope[index] -= parity ? -1 : 1;
            for (int& slope : next.slope) slope /= 2;

            bool viable = true;
            for (int x = 0; x < words; ++x) {
                low[x] += literal(b_digit, x) << j;
                if (!(forced_small & flag(x))) continue;
                bool match = false;
                for (int b = low[x]; b < row.start; b += 2 << j) {
                    if (row.displacement(b) == difference[x]) match = true;
                }
                viable &= match;
            }
            if (viable) extend_prefix(next, j+1, new_variables);
            for (int x = 0; x < words; ++x) low[x] -= literal(b_digit, x) << j;
        }
    }

    void test_slopes(int endpoint) {
        Affine h;
        int sum = 0;
        for (int value : sample) sum += value;
        const int numerator = inverted ? sum-endpoint : sum-n*endpoint;
        if (numerator % 5) return;
        const int quotient = numerator/5;
        h.offset = inverted ? quotient : endpoint;
        for (int i = 0; i < n; ++i)
            h.slope[i] = inverted ? sample[i]-quotient : quotient+endpoint-sample[i];
        for (int k = 1; k <= 8; ++k) {
            const int m = 1 << k;
            int cost = 0;
            for (int slope : h.slope) {
                int r = (slope % m + m) % m;
                cost += std::min(r, m-r);
            }
            if (cost > 2*(m-1)) return;
        }
        forced_small = 0;
        for (int x = 0; x < words; ++x) {
            difference[x] = h.at(x);
            if (!(accepted & flag(x))) continue;
            if (std::find(shifts.begin(), shifts.end(), difference[x]) == shifts.end()) return;
            if (!row.eventual(difference[x])) forced_small |= flag(x);
        }
        ++candidates;
        if (32 % row.period != 0 && !forced_small) {
            // If the high-word zero face is empty, the game is periodic everywhere.
            // Fix this possible exceptional variable and the parity input to zero:
            // the four-variable singleton obstruction then applies.
            assert(std::count_if(h.slope.begin(), h.slope.end(), [](int v){return v != 0;}) <= 1);
            ++always_periodic;
        }
        extend_prefix(h, 0, 0);
    }

    void choose_samples(int endpoint, int position, int first) {
        if (position == n) {
            test_slopes(endpoint);
            return;
        }
        for (int j = first; j < static_cast<int>(shifts.size()); ++j) {
            sample[position] = shifts[j];
            choose_samples(endpoint, position+1, j);
        }
    }

public:
    Search(const Row& selected, bool inverse, const std::vector<Face>& catalogue)
        : row(selected), inverted(inverse), shifts(row.offsets), faces(catalogue) {
        std::sort(shifts.begin(), shifts.end());
        shifts.erase(std::unique(shifts.begin(), shifts.end()), shifts.end());
        for (int x = 0; x < words; ++x)
            if ((ones(x) % 5 == 0) != inverted) accepted |= flag(x);
    }
    void run() {
        for (int endpoint : shifts) choose_samples(endpoint, 0, 0);
        if (32 % row.period == 0) {
            std::cout << "inverted=" << inverted << " slopes=" << candidates
                      << " prefixes=" << prefixes << " admissible zero faces=0\n";
            return;
        }
        std::cout << "inverted=" << inverted << " slopes=" << candidates
                  << " periodic-only candidates=" << always_periodic << " prefixes=" << prefixes
                  << " compatible faces=" << compatible << " grouped=" << grouped
                  << " affine solutions=0\n";
    }
};
} // namespace

int main(int argc, char** argv) {
    const auto faces = make_faces();
    if (argc == 1) {
        for (bool inverted : {false, true}) Search(certified_rows[9], inverted, faces).run();
    } else if (argc == 2 && std::string_view(argv[1]) == "--rows-through-eight") {
        for (int a = 0; a <= 8; ++a) {
            std::cout << "row " << a << "\n";
            for (bool inverted : {false, true}) Search(certified_rows[a], inverted, faces).run();
        }
    } else {
        std::cerr << "Usage: six_input_row9 [--rows-through-eight]\n";
        return 2;
    }
}
