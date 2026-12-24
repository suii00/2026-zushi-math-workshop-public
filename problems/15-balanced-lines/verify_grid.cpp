// Exhaustively compute the best spanned line for every subset of an integer grid.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

using Mask = std::uint32_t;

struct Point { int x, y; };
struct Line { Mask left, right, on; };

std::vector<Line> spanned_lines(const std::vector<Point>& points) {
    std::set<std::pair<Mask, Mask>> seen;
    std::vector<Line> lines;
    for (int i = 0; i < static_cast<int>(points.size()); ++i) {
        for (int j = 0; j < i; ++j) {
            const auto a = points[i], b = points[j];
            Mask left = 0, right = 0, on = 0;
            for (int k = 0; k < static_cast<int>(points.size()); ++k) {
                const auto c = points[k];
                const int det = (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x);
                const Mask bit = Mask{1} << k;
                if (det > 0) left |= bit;
                else if (det < 0) right |= bit;
                else on |= bit;
            }
            if (right < left) std::swap(right, left);
            if (seen.emplace(left, right).second) lines.push_back({left, right, on});
        }
    }
    // Visiting likely middle cuts first only speeds up the early exit at zero.
    const auto imbalance = [](const Line& line) {
        return std::abs(std::popcount(line.left) - std::popcount(line.right));
    };
    std::sort(lines.begin(), lines.end(), [&](const Line& a, const Line& b) {
        return imbalance(a) < imbalance(b);
    });
    return lines;
}

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "Usage: verify_grid WIDTH HEIGHT\n";
        return 2;
    }
    const int width = std::stoi(argv[1]), height = std::stoi(argv[2]);
    if (width < 1 || width > 30 || height < 1 || height > 30 || width * height > 30) {
        std::cerr << "Use a nonempty grid with at most 30 sites.\n";
        return 2;
    }
    std::vector<Point> points;
    for (int y = 0; y < height; ++y) {
        for (int x = 0; x < width; ++x) points.push_back({x, y});
    }
    const auto lines = spanned_lines(points);
    const Mask end = Mask{1} << points.size();
    std::map<std::pair<int, int>, std::uint64_t> histogram;
    std::map<std::pair<int, int>, Mask> example;
    for (Mask subset = 1; subset < end; ++subset) {
        const int size = std::popcount(subset);
        if (size < 2) continue;
        int best = size;
        for (const auto& line : lines) {
            const Mask incident = subset & line.on;
            if (incident == 0 || (incident & (incident - 1)) == 0) continue;
            const int diff = std::popcount(subset & line.left) - std::popcount(subset & line.right);
            best = std::min(best, std::abs(diff));
            if (best == 0) break;
        }
        const auto key = std::make_pair(size % 2, best);
        ++histogram[key];
        example.emplace(key, subset);
    }
    for (const auto& [key, count] : histogram) {
        std::cout << (key.first ? "odd" : "even") << " n, minimum = " << key.second
                  << ": " << count << " subsets; first mask = " << example.at(key) << '\n';
    }
}
