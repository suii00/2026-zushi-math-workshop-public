// CN(6,2), second stage. C++20 with assertions enabled.
#include "layer_kernel.hpp"

namespace {
constexpr int targets[] = {62, 68, 70, 73, 75};
Config first_return, second_return;
std::array<std::array<std::vector<int>, top-base>, last+1> events;
std::array<std::array<int, 2>, sample> before;
Witness lower_bound[2];

template<bool validate>
void height_step(int r, const std::array<int, top>& expected, int count) {
    int recorded[] = {top, top};
    Future free = scan<validate>(r, expected, count, [&](int d, int b) {
        if (d == 109 || d == 131) recorded[d == 131] = b;
        if (r >= T && d >= 62 && d <= last)
            events[d][b-base].push_back(r-T);
    });
    if (r >= T) {
        for (int d : targets) assert(!free.has(d) || path[r % block][d] == d);
        if (r%T < sample) {
            for (int j = 0; j < 2; ++j) {
                if (r < 2*T) before[r%T][j] = recorded[j];
                else lower_bound[j].record(before[r%T][j], recorded[j], r%T);
            }
        }
    }
}

void summary() {
    for (int d : targets) {
        int p = 1, largest = -1;
        for (int b = base; b < top; ++b) {
            auto& v = events[d][b-base];
            if (v.empty()) continue;
            largest = b;
            p = std::max(p, least_period(v, 2*T));
        }
        assert(largest >= base && p >= short_period);
        std::printf("d %d maximum %d period %d\n", d, largest, p);
    }
    for (int j = 0; j < 2; ++j) {
        auto w = lower_bound[j];
        std::printf("d %d at %d heights %d/%d\n", j == 0 ? 109 : 131, w.r, w.a, w.b);
    }
}
} // namespace

int main() {
    initialize();
    std::array<int, top> expected{};
    for (int r = 0; r < short_period; ++r) {
        expected.fill(-1);
        int n = difference_step(r, expected);
        height_step<true>(r, expected, n);
    }
    assert(compare() >= base && active == next_endpoints());
    std::printf("matched both sweeps for %d rows, exact base %d\n", short_period, base);
    std::fflush(stdout);
    for (int r = short_period; r < 3*T; ++r) {
        height_step<false>(r, expected, 0);
        if (r+1 == T) first_return = active;
        if (r+1 == 2*T) second_return = active;
    }
    assert(first_return == active);
    std::printf("height cutoffs %d %d\n", common(first_return, second_return),
                common(first_return, active));
    summary();
}
