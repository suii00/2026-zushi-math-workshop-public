// CN(6,2), gaps 72 and 74. Record the boundary changes at period doublings.
#define ZUSHI_LADDER_WORDS 7
#include "layer_kernel.hpp"

namespace {
constexpr int jumps[] = {260, 268, 274, 280, 296, 300, 304, 314, 350, 360, 362, 364, 366};
constexpr int n = sizeof(jumps)/sizeof(jumps[0]);
std::array<std::array<Future, 3>, n> seam;
std::array<std::array<std::vector<int>, top-base>, 2> positions;
Config one, two;

Future boundary(int b) {
    if (b >= base) return active[b-base];
    Future s{};
    for (int d = 0; d < b; ++d)
        if ((row[d+1].part[b/64] >> (b%64)) & 1) s.put(d);
    return s;
}

int weight(Future a, Future b = {}) {
    int sum = 0;
    for (int j = 0; j < K; ++j) sum += std::popcount(a.x[j] ^ b.x[j]);
    return sum;
}

// Offsets are relative to H. For heights 364 and 366 the driver period is T.
// At 366 use H+T as the beginning, once height 364 has settled.
void snapshot(int offset) {
    for (int i = 0; i < n; ++i) {
        int t = i < n-2 ? 1 << (16+i) : T;
        for (int phase = 0; phase < 3; ++phase)
            if (offset == (jumps[i] == 366 ? T : 0)+phase*t)
                seam[i][phase] = boundary(jumps[i]);
    }
}

struct Status {
    int unmatched = 0, parity_index = 0;
    void miss(int r) {
        ++unmatched;
        parity_index ^= r;
    }
};

Status info[3][2];

template<bool validate>
void step(int r, const std::array<int, top>& expected, int count) {
    bool paired[2] = {active[364-base].has(0), active[366-base].has(0)};
    Future free = scan<validate>(r, expected, count, [&](int d, int b) {
        assert(d > 0);
        if (b == 364 || b == 366) paired[b == 366] = true;
        if (r >= T && (d == 72 || d == 74)) positions[d == 74][b-base].push_back(r-T);
    });
    for (int i : {0, 1}) if (!paired[i]) info[r/T][i].miss(r%T);
    if (r >= T) {
        for (int d : {72, 74}) assert(!free.has(d) || path[r%block][d] == d);
    }
    int next = r+1;
    if (std::has_single_bit(unsigned(next)) || next == 3*T) snapshot(next);
}

void report() {
    for (int i = 0; i < n; ++i) {
        auto& w = seam[i];
        assert(w[0] != w[1]);
        assert(w[2] == (jumps[i] == 364 ? w[1] : w[0]));
        std::printf("b %d weights %d %d %d distances %d %d\n", jumps[i],
                    weight(w[0]), weight(w[1]), weight(w[2]),
                    weight(w[0], w[1]), weight(w[1], w[2]));
    }
    for (int j : {0, 1}) {
        std::printf("b %d unmatched", 364+2*j);
        for (auto& x : info) std::printf(" %d", x[j].unmatched);
        std::printf(" first two blocks XOR %d\n", info[0][j].parity_index ^ info[1][j].parity_index);
    }
    for (int d : {72, 74}) {
        int largest = -1, p = 1;
        for (int b = base; b < top; ++b) {
            const auto& v = positions[d == 74][b-base];
            if (!v.empty()) {
                largest = b;
                p = std::max(p, least_period(v, 2*T));
            }
        }
        assert(largest >= base && p >= short_period);
        std::printf("d %d maximum %d period %d\n", d, largest, p);
    }
}
} // namespace

int main() {
    initialize();
    snapshot(0);
    std::array<int, top> expected{};
    for (int r = 0; r < short_period; ++r) {
        expected.fill(-1);
        int count = difference_step(r, expected);
        step<true>(r, expected, count);
    }
    assert(compare() >= base && active == next_endpoints());
    std::printf("matched both sweeps %d rows, base %d\n", short_period, base);
    std::fflush(stdout);
    for (int r = short_period; r < 3*T; ++r) {
        step<false>(r, expected, 0);
        if (r+1 == T) one = active;
        if (r+1 == 2*T) two = active;
    }
    assert(common(one, two) == 366 && one == active);
    std::printf("height cutoffs %d %d\n", common(one,two), common(one,active));
    report();
}
