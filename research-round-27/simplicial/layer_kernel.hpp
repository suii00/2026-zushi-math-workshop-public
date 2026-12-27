#pragma once
// CN(6,2): change the sweep from differences to heights.
// C++20. Reuse the low masks and check the first interval in both orders.
#define ZUSHI_LADDER_NO_MAIN
#include "ladder.cpp"

namespace {
constexpr int base = 300, top = K == 6 ? 376 : 416, short_period = 1 << 21;
static_assert(top <= 64*K);

struct Future {
    std::array<Word, K> x{};
    bool operator==(const Future&) const = default;
    bool has(int d) const { return (x[d/64] >> (d%64)) & 1; }
    void put(int d) { x[d/64] |= Word(1) << (d%64); }
    void advance() {
        for (int k = 0; k+1 < K; ++k) x[k] = (x[k] >> 1) | (x[k+1] << 63);
        x[K-1] >>= 1;
    }
};

using Config = std::array<Future, top-base>;
std::array<Future, short_period> open_edges;
std::array<Config, block> legal;
Config active;

Config next_endpoints() {
    Config result{};
    for (int b = base; b < top; ++b)
        for (int d = 0; d < b; ++d)
            if ((row[d+1].part[b/64] >> (b%64)) & 1) result[b-base].put(d);
    return result;
}

void initialize() {
    for (int h = 0; h < first+3*block; ++h) {
        if (h == first) check = full;
        full.step(h);
    }
    for (int d = 0; d <= W; ++d) {
        for (int m = 0; m < 7; ++m) assert(full.state[d][m] == check.state[d][m]);
        row[d] = full.state[d][7];
    }
    for (int r = 0; r < block; ++r)
        for (int b = base; b < top; ++b)
            for (int d = 0; d <= b; ++d)
                if (!((bans[r][d].part[b/64] >> (b%64)) & 1))
                    legal[r][b-base].put(d);
    for (int h = first+3*block; h < H; ++h) fast(h);
    saved = row;
    active = next_endpoints();
}

// A bit added to a column of the old state records a newly chosen height.
int difference_step(int r, std::array<int, top>& expected) {
    Line old = row;
    fast(H+r);
    int count = 0;
    for (int d = 0; d < top; ++d) {
        int b = 64*K;
        for (int k = d/64; k < K; ++k) {
            Word added = row[d].part[k] ^ old[d+1].part[k];
            if (added) {
                b = 64*k + std::countr_zero(added);
                break;
            }
        }
        if (b >= base) open_edges[r].put(d);
        if (base <= b && b < top) {
            expected[d] = b;
            ++count;
        }
    }
    return count;
}

template<bool validate, class Report>
Future scan(std::uint64_t r, const std::array<int, top>& expected, int count, Report report) {
    Future free = open_edges[r % short_period];
    const auto& allowed = legal[r % block];
    for (int b = base; b < top; ++b) {
        auto& occupied = active[b-base];
        if (!occupied.has(0)) {
            for (int k = 0; k < K; ++k) {
                Word yes = free.x[k] & allowed[b-base].x[k] & ~occupied.x[k];
                if (!yes) continue;
                Word one = yes & -yes;
                occupied.x[k] |= one;
                free.x[k] ^= one;
                int d = 64*k + std::countr_zero(one);
                if constexpr (validate) {
                    assert(expected[d] == b);
                    --count;
                }
                report(d, b);
                break;
            }
        }
        occupied.advance();
    }
    if constexpr (validate) assert(count == 0);
    return free;
}

int common(const Config& a, const Config& b) {
    for (int i = base; i < top; ++i)
        if (a[i-base] != b[i-base]) return i;
    return top;
}

} // namespace
