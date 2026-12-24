#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <utility>
#include <vector>

using Point = std::array<std::int64_t, 3>;
using Wide = __int128;
using Ray = std::array<Wide, 2>;
using Cone = std::array<Ray, 2>;
using Bits = std::vector<std::uint64_t>;

struct Cell {
    std::array<Point, 2> ends;
    std::array<Cone, 21> rays;
    std::vector<std::pair<int, int>> low_balance;
};

int sign(Wide n) { return (n > 0) - (n < 0); }

Point read_point(std::istream& input) {
    Point p;
    for (auto& x : p) input >> x;
    return p;
}

Ray ray_from(const Point& old, const Point& p) {
    return {Wide(old[2]) * p[0] - Wide(p[2]) * old[0],
            Wide(old[2]) * p[1] - Wide(p[2]) * old[1]};
}

Wide area(const Ray& a, const Ray& b) { return a[0] * b[1] - a[1] * b[0]; }

int side_mask(const Cone& a, const Cone& b) {
    int signs = 0;
    for (const Ray& u : a) {
        for (const Ray& v : b) signs |= 1 << (sign(area(u, v)) + 1);
    }
    // Every actual ray uses strictly positive coefficients for both endpoints.
    if (signs & 1) return (signs & 4) ? 7 : 1;
    return (signs & 4) ? 4 : 2;
}

bool old_new_witness(const Cell& a, const Cell& b, const Cell& c) {
    for (const auto& [old, constant] : a.low_balance) {
        int first = side_mask(a.rays[old], b.rays[old]);
        int second = side_mask(a.rays[old], c.rays[old]);
        bool small = true;
        for (int i = 0; i < 3; ++i) {
            for (int j = 0; j < 3; ++j) {
                if ((first & (1 << i)) && (second & (1 << j)) &&
                    std::abs(constant + i + j - 2) > 1) {
                    small = false;
                }
            }
        }
        if (small) return true;
    }
    return false;
}

int main(int argc, char** argv) {
    assert(argc == 2);
    std::ifstream data(argv[1]);
    int old_count, cell_count, rows;
    data >> old_count >> cell_count >> rows;
    assert(old_count == 21 && cell_count == 27319 && rows == 24);
    std::array<Point, 21> old;
    for (auto& p : old) p = read_point(data);
    std::vector<Cell> cells(cell_count);
    for (Cell& cell : cells) {
        for (Point& p : cell.ends) p = read_point(data);
        for (int i = 0; i < old_count; ++i) {
            Cone& cone = cell.rays[i];
            cone = {ray_from(old[i], cell.ends[0]), ray_from(old[i], cell.ends[1])};
            Ray middle = {cone[0][0] + cone[1][0], cone[0][1] + cone[1][1]};
            int score = 0;
            for (const Point& p : old) score += sign(area(middle, ray_from(old[i], p)));
            if (std::abs(score) <= 3) cell.low_balance.emplace_back(i, score);
        }
    }

    std::vector<Point> lines(rows);
    std::vector<int> imbalance(rows);
    for (int i = 0; i < rows; ++i) {
        lines[i] = read_point(data);
        data >> imbalance[i];
        assert(imbalance[i] >= 2);
    }
    assert(data);
    std::map<std::vector<int>, std::vector<int>> grouped;
    for (int k = 0; k < cell_count; ++k) {
        std::vector<int> profile;
        for (const Point& line : lines) {
            Wide v = 0;
            for (int i = 0; i < 3; ++i) {
                v += Wide(line[i]) * (cells[k].ends[0][i] + cells[k].ends[1][i]);
            }
            profile.push_back(sign(v));
        }
        grouped[profile].push_back(k);
    }

    std::vector<std::vector<int>> profiles, members;
    for (const auto& [s, ids] : grouped) {
        profiles.push_back(s);
        members.push_back(ids);
    }
    const int g = profiles.size();
    const int width = (g + 63) / 64;
    std::vector<std::array<Bits, 2>> allowed(rows);
    for (int row = 0; row < rows; ++row) {
        for (int cutoff : {0, 1}) {
            allowed[row][cutoff].resize(width);
            for (int p = 0; p < g; ++p) {
                if (profiles[p][row] >= cutoff) allowed[row][cutoff][p / 64] |=
                    std::uint64_t(1) << (p % 64);
            }
        }
    }

    std::uint64_t profile_total = 0, triples = 0, unresolved = 0;
    for (int a = 0; a < g; ++a) {
        for (int b = a; b < g; ++b) {
            std::vector<std::pair<int, int>> restrictions;
            bool possible = true;
            for (int i = 0; i < rows; ++i) {
                int cutoff = 2 - imbalance[i] - profiles[a][i] - profiles[b][i];
                if (cutoff > 1) {
                    possible = false;
                    break;
                }
                if (cutoff >= 0) restrictions.emplace_back(i, cutoff);
            }
            if (!possible) continue;
            for (int block = b / 64; block < width; ++block) {
                std::uint64_t common = ~std::uint64_t(0);
                for (const auto& [i, cut] : restrictions) common &= allowed[i][cut][block];
                if (block == b / 64) common &= ~std::uint64_t(0) << (b % 64);
                while (common) {
                    int c = 64 * block + std::countr_zero(common);
                    common &= common - 1;
                    if (c >= g) break;
                    ++profile_total;
                    for (int p : members[a]) {
                        for (int q : members[b]) {
                            if ((a == b && p > q) || (p == q && cells[p].ends[0] == cells[p].ends[1])) continue;
                            for (int r : members[c]) {
                                if ((b == c && q > r) || (q == r && cells[q].ends[0] == cells[q].ends[1])) continue;
                                ++triples;
                                if (!old_new_witness(cells[p], cells[q], cells[r]) &&
                                    !old_new_witness(cells[q], cells[p], cells[r]) &&
                                    !old_new_witness(cells[r], cells[p], cells[q])) {
                                    ++unresolved;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    std::cout << "old profiles " << g << ", compatible profile triples " << profile_total
              << ", compatible cell triples " << triples << ", unresolved " << unresolved << '\n';
    assert(unresolved == 0);
}
