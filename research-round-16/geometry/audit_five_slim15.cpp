#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>

using Axes = std::array<int, 5>;
struct Cut { int point; unsigned mask; };

int main(int argc, char** argv) {
    assert(argc == 2);
    std::ifstream in(argv[1]);
    int lines, points;
    in >> lines >> points;
    assert(lines == 135);
    std::vector<int> rare(lines), degree(points);
    std::vector<std::vector<int>> meet(lines, std::vector<int>(lines));
    for (int& v : rare) in >> v;
    for (int& v : degree) in >> v;
    for (auto& row : meet) for (int& v : row) in >> v;
    assert(in);
    std::vector<std::set<int>> supports(points);
    std::vector<std::vector<bool>> edge(lines,std::vector<bool>(lines));
    for (int i = 0; i < lines; ++i) for (int j = i + 1; j < lines; ++j) {
        int p = meet[i][j];
        if (p < 0) continue;
        supports[p].insert(i);
        supports[p].insert(j);
        edge[i][j] = edge[j][i] = degree[p] == 1;
    }
    std::vector<int> normal, special;
    for (int i = 0; i < lines; ++i) (rare[i] ? special : normal).push_back(i);
    std::array<std::array<std::array<int, 9>, 2>, 3> results{};
    const auto audit = [&](const Axes& axes, bool with_triple) {
        std::array<Cut, 10> cuts{};
        int count = 0;
        for (int i = 0; i < 5; ++i) for (int j = i + 1; j < 5; ++j) {
            int p = meet[axes[i]][axes[j]];
            if (p < 0) continue;
            int k = 0;
            while (k < count && cuts[k].point != p) ++k;
            if (k == count) cuts[count++] = {p, 0};
            cuts[k].mask |= (1U << i) | (1U << j);
        }
        int upper = 1;
        for (int i : axes) upper += rare[i];
        for (int j = 0; j < count; ++j) {
            upper += degree[cuts[j].point] + (std::popcount(cuts[j].mask) == 3);
        }
        if (upper < 6) return;
        for (unsigned selected = 0; selected < (1U << count); ++selected) {
            int three = 0, fixed = 0, score = 0;
            std::array<int, 5> singles{3, 3, 3, 3, 3};
            for (int j = 0; j < count; ++j) if (selected & (1U << j)) {
                ++fixed;
                three += std::popcount(cuts[j].mask) == 3;
                score += degree[cuts[j].point];
                for (int i = 0; i < 5; ++i) if (cuts[j].mask & (1U << i)) --singles[i];
            }
            if (with_triple != (three > 0) || *std::min_element(singles.begin(), singles.end()) < 0) continue;
            int outside = 8 - fixed;
            for (int i = 0; i < 5; ++i) {
                outside -= singles[i];
                if (singles[i]) score += singles[i] + rare[axes[i]];
            }
            if (outside < 0 || outside > 1) continue;
            score += 2 * outside;
            if (score >= 6) {
                assert(three <= 2 && score <= 8);
                ++results[three][outside][score];
            }
        }
    };

    const int n = normal.size();
    for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j)
    for (int k = j + 1; k < n; ++k) for (int l = k + 1; l < n; ++l) {
        int a = normal[i], b = normal[j], c = normal[k], d = normal[l];
        int count = edge[a][b] + edge[a][c] + edge[a][d] + edge[b][c] + edge[b][d] + edge[c][d];
        if (count >= 4) for (int e : special) audit({a, b, c, d, e}, false);
        if (!count) continue;
        for (int m = l + 1; m < n; ++m) {
            int e = normal[m];
            if (count + edge[a][e] + edge[b][e] + edge[c][e] + edge[d][e] >= 5)
                audit({a, b, c, d, e}, false);
        }
    }

    std::set<Axes> with_triple;
    for (const auto& axes : supports) {
        assert(axes.size() <= 3);
        if (axes.size() != 3) continue;
        std::array<int, 3> a{};
        std::copy(axes.begin(), axes.end(), a.begin());
        for (int i = 0; i < lines; ++i) if (!axes.count(i)) {
            for (int j = i + 1; j < lines; ++j) if (!axes.count(j)) {
                Axes candidate{a[0], a[1], a[2], i, j};
                std::sort(candidate.begin(), candidate.end());
                with_triple.insert(candidate);
            }
        }
    }
    for (const auto& axes : with_triple) audit(axes, true);
    int total = 0;
    for (int a = 0; a <= 2; ++a) for (int b = 0; b <= 1; ++b) for (int c = 6; c <= 8; ++c) {
        if (int n = results[a][b][c]) {
            total += n;
            std::cout << "triple concurrences " << a << ", outside " << b << ", cap " << c
                      << ", layouts " << n << '\n';
        }
    }
    std::cout << "total layouts " << total << '\n';
    assert(total == 1053);
}
