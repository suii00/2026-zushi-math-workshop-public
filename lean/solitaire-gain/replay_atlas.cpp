// Independent census check. Read the original v1.0.0 tree/unicyclic CSVs on stdin.
// Entries in these files are unquoted and contain no commas within a field.
#include <algorithm>
#include <bit>
#include <cassert>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

#ifdef NDEBUG
#error This checker requires assertions
#endif

struct Range {
    int low = 0;
    int high = 0;
};

struct Board {
    std::vector<unsigned> neighbors;
    std::vector<Range> memo;
    int states = 0;

    Range solve(unsigned occupied) {
        Range& r = memo[occupied];
        if (r.high) return r;
        ++states;
        r.low = std::popcount(occupied);
        // b is the middle peg. A start a and a landing c must have opposite
        // occupancy and both be neighbors of b. The edge ac is immaterial.
        for (unsigned bs = occupied; bs; bs &= bs - 1) {
            unsigned b = bs & -bs;
            unsigned nb = neighbors[std::countr_zero(b)];
            for (unsigned cs = nb & ~occupied; cs; cs &= cs - 1) {
                unsigned c = cs & -cs;
                for (unsigned as = nb & occupied; as; as &= as - 1) {
                    unsigned a = as & -as;
                    Range next = solve(occupied ^ (a | b | c));
                    r.low = std::min(r.low, next.low);
                    r.high = std::max(r.high, next.high);
                }
            }
        }
        if (!r.high) r.high = r.low;
        return r;
    }
};

int main() {
    int trees = 0, cycles = 0;
    long long states = 0;
    for (std::string line; std::getline(std::cin, line); ) {
        if (line.starts_with("id,")) continue;
        std::istringstream row(line);
        std::vector<std::string> fields;
        for (std::string s; std::getline(row, s, ','); ) fields.push_back(s);
        assert(fields.size() == 10);
        int n = std::stoi(fields[1]);
        assert(4 <= n && n <= 14);
        Board board{std::vector<unsigned>(n), std::vector<Range>(1u << n)};
        std::istringstream edges(fields[2]), minima(fields[7]), maxima(fields[8]);
        int a, b, count = 0;
        char dash;
        while (edges >> a >> dash >> b) {
            assert(dash == '-' && 0 <= a && a < n && 0 <= b && b < n && a != b);
            board.neighbors[a] |= 1u << b;
            board.neighbors[b] |= 1u << a;
            ++count;
        }
        assert(edges.eof() && (count == n - 1 || count == n));
        if (count == n) ++cycles;
        else ++trees;
        Range all{n, 0};
        for (int h = 0; h < n; ++h) {
            Range r = board.solve(((1u << n) - 1) ^ (1u << h));
            int low, high;
            assert(minima >> low && maxima >> high);
            assert(low == r.low && high == r.high);
            all.low = std::min(all.low, r.low);
            all.high = std::max(all.high, r.high);
        }
        assert(std::stoi(fields[5]) == all.low && std::stoi(fields[6]) == all.high);
        assert(std::stoi(fields[9]) == board.states);
        states += board.states;
    }
    std::cout << "trees " << trees << " unicyclic " << cycles
              << " states " << states << '\n';
    assert(trees == 5444 && cycles == 61130);
}
