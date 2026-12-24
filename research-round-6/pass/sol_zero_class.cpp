// Independently verify the four-column profiles of the old all-zero class.
// Usage: c++ -O3 -std=c++17 sol_zero_class.cpp -o sol_zero_class
//        ./sol_zero_class zero_class.txt
#include <array>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

constexpr int prefix_side = 64;
constexpr int side = prefix_side * 16;
using Profile = std::vector<int>;

// Each ray needs only its first losing position. In lexicographic order all
// ordinary moves go backwards, and a move to the no-pass layer wins precisely
// when a nonterminal position has xor zero.
class LosingPositions {
public:
    LosingPositions() {
        std::vector<unsigned char> along_a(side * side, 0);
        for (int a = 0; a < side; ++a) {
            std::array<unsigned char, side> along_b{};
            for (int b = 0; b < side; ++b) {
                for (int c = 0; c < side; ++c) {
                    if (along_a[b * side + c] || along_b[c]) continue;
                    if ((a ^ b ^ c) == 0 && (a || b || c)) continue;
                    along_a[b * side + c] = along_b[c] = 1;
                    first_[a * side + b] = c;
                    ++count;
                    break;
                }
            }
        }
    }

    // A suffix of d columns is a triple of d-bit values. Store successful
    // suffixes in increasing order of their ordinary integer triple encoding.
    Profile profile(int a, int b, int c, int d) const {
        const int size = 1 << d;
        Profile accepted;
        for (int x = 0; x < size; ++x) {
            for (int y = 0; y < size; ++y) {
                const int z = first_[(a * size + x) * side + b * size + y] - c * size;
                if (0 <= z && z < size) accepted.push_back((x * size + y) * size + z);
            }
        }
        return accepted;
    }

    bool old_zero(int a, int b, int c) const {
        for (int d = 0; d <= 3; ++d) {
            if (!profile(a, b, c, d).empty()) return false;
        }
        return true;
    }

    int count = 0;

private:
    std::vector<int> first_ = std::vector<int>(side * side, -1);
};

int main(int argc, char** argv) {
    try {
        if (argc != 2) throw std::runtime_error("supply the saved witness file");
        const LosingPositions positions;
        std::set<Profile> all;
        int old_zero_prefixes = 0;
        for (int a = 0; a < prefix_side; ++a) {
            for (int b = 0; b < prefix_side; ++b) {
                for (int c = 0; c < prefix_side; ++c) {
                    if (!positions.old_zero(a, b, c)) continue;
                    ++old_zero_prefixes;
                    all.insert(positions.profile(a, b, c, 4));
                }
            }
        }

        std::ifstream input(argv[1]);
        if (!input) throw std::runtime_error("cannot open witness file");
        std::set<Profile> supplied;
        for (int code; input >> code;) {
            const int a = code / 65536, b = code / 256 % 256, c = code % 256;
            if (code < 0 || a >= prefix_side || b >= prefix_side || c >= prefix_side)
                throw std::runtime_error("witness outside [0,64)^3");
            if (!positions.old_zero(a, b, c))
                throw std::runtime_error("witness has a nonzero old profile");
            if (!supplied.insert(positions.profile(a, b, c, 4)).second)
                throw std::runtime_error("duplicate four-column witness profile");
        }
        if (!input.eof()) throw std::runtime_error("bad witness file format");
        if (supplied != all || all.size() != 755 || all.count(Profile{}) != 1)
            throw std::runtime_error("unexpected set of four-column profiles");

        std::cout << "side=" << side << " losing_positions=" << positions.count
                  << " old_zero_prefixes=" << old_zero_prefixes
                  << " distinct_four_column_profiles=" << all.size()
                  << " witness_profiles=" << supplied.size() << " sets_equal=true\n";
        for (const std::array<int, 3> p : {std::array<int, 3>{0, 0, 2}, {3, 10, 13}}) {
            std::cout << "prefix " << p[0] << ' ' << p[1] << ' ' << p[2] << " accepted suffixes:";
            for (const int v : positions.profile(p[0], p[1], p[2], 4))
                std::cout << " (" << v / 256 << ',' << v / 16 % 16 << ',' << v % 16 << ')';
            std::cout << '\n';
        }
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
