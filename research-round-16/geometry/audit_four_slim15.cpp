#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>

struct Cut {
    int point;
    unsigned mask;
};

int main(int argc, char** argv) {
    assert(argc == 2);
    std::ifstream in(argv[1]);
    int lines, points;
    in >> lines >> points;
    assert(lines == 135);
    std::vector<int> rare(lines), rich_degree(points);
    std::vector<std::vector<int>> meet(lines, std::vector<int>(lines));
    for (int& r : rare) in >> r;
    for (int& d : rich_degree) in >> d;
    for (auto& row : meet) {
        for (int& p : row) in >> p;
    }
    assert(in);
    std::array<int, 17> layouts{};
    int quadruples = 0, high_quadruples = 0;
    for (int a = 0; a < lines; ++a) for (int b = a + 1; b < lines; ++b)
    for (int c = b + 1; c < lines; ++c) for (int d = c + 1; d < lines; ++d) {
        const std::array<int, 4> axis{a, b, c, d};
        std::array<Cut, 6> cuts{};
        int count = 0;
        for (int i = 0; i < 4; ++i) for (int j = i + 1; j < 4; ++j) {
            int p = meet[axis[i]][axis[j]];
            if (p < 0) continue;
            int k = 0;
            while (k < count && cuts[k].point != p) ++k;
            if (k == count) cuts[count++] = {p, 0};
            cuts[k].mask |= (1U << i) | (1U << j);
        }
        int preliminary = 4;
        for (int i : axis) preliminary += rare[i];
        for (int j = 0; j < count; ++j) {
            if (std::popcount(cuts[j].mask) == 4) continue;
            preliminary += rich_degree[cuts[j].point] + (std::popcount(cuts[j].mask) == 3);
        }
        if (preliminary < 8) continue;
        int largest = 0;
        for (unsigned set = 0; set < (1U << count); ++set) {
            std::array<int, 4> remainder{3, 3, 3, 3};
            int total = 0, anchors = 0;
            bool possible = true;
            for (int j = 0; j < count; ++j) if (set & (1U << j)) {
                unsigned mask = cuts[j].mask;
                if (std::popcount(mask) == 4) { possible = false; break; }
                ++anchors;
                total += rich_degree[cuts[j].point];
                for (int i = 0; i < 4; ++i) if (mask & (1U << i)) --remainder[i];
            }
            if (!possible || *std::min_element(remainder.begin(), remainder.end()) < 0) continue;
            int singles = 0;
            for (int i = 0; i < 4; ++i) {
                singles += remainder[i];
                if (remainder[i]) total += rare[axis[i]];
            }
            int outside = 8 - singles - anchors;
            if (outside < 0) continue;
            total += singles + 2 * outside;
            if (total >= 8) {
                assert(total <= 9);
                ++layouts[total];
                largest = std::max(largest, total);
            }
        }
        quadruples += (largest >= 8);
        high_quadruples += (largest == 9);
    }
    std::cout << "axis quadruples " << quadruples << ", cap 9 quadruples " << high_quadruples
              << ", cap 8 layouts " << layouts[8] << ", cap 9 layouts " << layouts[9] << '\n';
    assert(quadruples == 180 && high_quadruples == 3 && layouts[8] == 495 && layouts[9] == 6);
}
