// CN(6,2), (1,b,1,h,1,h+d). Run with assertions enabled.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <string_view>
#include <vector>

#ifdef NDEBUG
#error Assertions are required
#endif

namespace {
using Word = std::uint64_t;
using Masks = std::array<Word, 8>;
using Heights = std::array<int, 8>;
constexpr int D = 50, H = 1048576, T = 196608, N = H + T;
constexpr int U = 212, V = U + D, B = 511;

Masks reflect(Masks a) {
    std::swap(a[1], a[2]);
    std::swap(a[5], a[6]);
    return a;
}

// Each mask has a set of candidate heights b. Process lowest word first.
template<int K>
struct Machine {
    static constexpr int width = 64*K - 1 + 3;
    using Cell = std::array<Masks, K>;
    std::array<Cell, width + 2> state{};

    template<int L>
    void project(Machine<L>& dest) const {
        static_assert(L <= K);
        for (int d = 0; d <= dest.width; ++d)
            std::copy_n(state[d].begin(), L, dest.state[d].begin());
    }

    template<class Report>
    void step(Report report) {
        Cell left;
        for (int k = 0; k < K; ++k)
            left[k] = reflect(state[1][k]);
        for (int d = 0; d <= width; ++d) {
            Heights b;
            b.fill(-1);
            Masks found{};
            for (int k = 0; k < K; ++k) {
                const Masks up = state[d+1][k], prev = left[k];
                Masks q{};
                for (int m = 0; m < 8; ++m) {
                    Word bad = found[m] | up[m] | prev[m];
                    if (m & 1) bad |= prev[m-1] | found[m-1] | -q[m-1];
                    if (m & 2) bad |= up[m-2]   | found[m-2] | -q[m-2];
                    if (m & 4) bad |= prev[m-4] | up[m-4] | q[m-4];
                    q[m] = (bad + 1) & ~bad;
                }
                for (int m = 0; m < 8; ++m) {
                    state[d][k][m] = up[m] | q[m];
                    left[k][m] = prev[m] | q[m];
                    if (q[m]) {
                        b[m] = 64*k + std::countr_zero(q[m]);
                        found[m] = ~Word(0);
                    }
                }
            }
            if (d <= D) report(d, b);
        }
    }
};

// Separate check. Enumerate all six edges in a rectangular box, without
// reflection, a width cutoff, or the bitset recurrence for possible b.
using Samples = std::array<std::array<Heights, D+1>, U+1>;

void reverse_moves(Samples& samples) {
    constexpr int stride = B + 1, row = stride * (V + 1);
    constexpr int cap[] = {1, B, 1, U, 1, V};
    constexpr int jump[] = {0, 1, 0, row, 0, stride};
    std::vector<unsigned char> winning((U+1)*row);
    for (auto& r : samples)
        for (auto& cell : r) cell.fill(-1);
    for (int u = 0; u <= U; ++u)
    for (int v = 0; v <= V; ++v)
    for (int b = 0; b <= B; ++b) {
        int index = u*row + v*stride + b;
        for (int m = 0; m < 8; ++m) {
            if (winning[index] & (1 << m)) continue;
            if (u <= v && v <= u+D) {
                int& pos = samples[u][v-u][m];
                assert(pos < 0);
                pos = b;
            }
            int heap[] = {m & 1, b, (m >> 1) & 1, u, m >> 2, v};
            for (int i = 0; i < 6; ++i) {
                int j = (i+1) % 6;
                int small = i%2 ? j : i;
                int large = i%2 ? i : j;
                for (int r = 0; r <= 1-heap[small]; ++r) {
                    int target = m + (r << (small/2));
                    for (int s = 1-r; s <= cap[large]-heap[large]; ++s)
                        winning[index + s*jump[large]] |= 1 << target;
                }
            }
        }
    }
}

// Return t if the eventual rule predicts absence, and -1 otherwise.
int predicted(int h, int d) {
    if (d == 3 && h%8 == 7) return 4;
    if ((d == 11 || d == 47) && h%4 == 3 && (h & (d+1))) return d+1;
    if (d%2 == 0 && d != 12 && d != 48 &&
        (d == 2 || !std::has_single_bit(unsigned(d))) && h%2 && (h & d))
        return d;
    return -1;
}

struct Peak {
    int value = -1, first = -1;
    void update(int x, int h) {
        if (value < x) {
            value = x;
            first = h;
        }
    }
};

struct Summary {
    Peak f, t, tail_f, tail_t;
    int last_exception = -1;
};
} // namespace

int main(int argc, char** argv) {
    int column = -1;
    if (argc != 1) {
        if (argc != 3 || std::string_view(argv[1]) != "--column") return 2;
        std::string_view s = argv[2];
        auto [ptr, ec] = std::from_chars(s.data(), s.data()+s.size(), column);
        if (ec != std::errc() || ptr != s.data()+s.size() || column < 0 || column > D)
            return 2;
    }
    Samples samples;
    reverse_moves(samples);
    Machine<8> wide;
    Machine<5> base;
    Machine<4> first, last;
    std::vector<std::array<std::int16_t, D+1>> f(N);
    std::vector<int> selected_t(N);
    Summary summary[D+1];
    int high = 0, latest = -1;
    for (int h = 0; h < N; ++h) {
        auto report = [&](int d, const Heights& b) {
            if (h <= U) assert(samples[h][d] == b);
            int t = B+1;
            for (int m : {5, 6, 7})
                if (b[m] >= 0) t = std::min(t, b[m]);
            assert(t <= (h <= U ? B : 319));
            assert(t >= d && t <= 2*h+d);
            assert(b[7] == -1 || b[7] == t);
            f[h][d] = b[7];
            if (d == column) selected_t[h] = t;
            auto& a = summary[d];
            a.f.update(b[7], h);
            a.t.update(t, h);
            if (t > 255) {
                ++high;
                latest = h;
            }
            if (h >= H) {
                assert(t <= 255);
                a.tail_f.update(b[7], h);
                a.tail_t.update(t, h);
            }
            if ((b[7] < 0 ? t : -1) != predicted(h, d)) a.last_exception = h;
            if (h == 97 && d == 30) assert(b[7] == -1 && b[5] == 209 && t == 209);
        };
        if (h <= U) {
            wide.step(report);
            if (h == U) wide.project(base);
        } else {
            base.step(report);
        }
        if (h == H-1) base.project(first);
        if (h == N-1) base.project(last);
    }
    assert(first.state == last.state);
    std::printf("box %d compared %d\n", (U+1)*(V+1)*(B+1)*8, (U+1)*(D+1)*(B+1)*8);
    std::printf("closed %d %d period %d\n", H-1, N-1, T);
    std::printf("t>255 %d last %d\n", high, latest);
    int rows = 0;
    std::puts("d start period max_f first_h max_t tail_max last_exception");
    for (int d = 0; d <= D; ++d) {
        int p = 1;
        for (; p < T; ++p) {
            if (T%p) continue;
            int h = H;
            while (h < N-p && f[h][d] == f[h+p][d]) ++h;
            if (h == N-p) break;
        }
        int start = H;
        while (start > 0 && f[start-1][d] == f[start-1+p][d]) --start;
        auto a = summary[d];
        assert(a.last_exception < start);
        assert(a.tail_f.value == a.tail_t.value);
        assert(std::has_single_bit(unsigned(p)));
        for (int h = 0; h < 64; ++h)
            assert(predicted(h, d) == predicted(h+p, d));
        std::printf("%d %d %d %d %d %d %d %d\n", d, start, p, a.f.value,
                    a.f.first, a.t.value, a.tail_f.value, a.last_exception);
        if (d == column) rows = start+p;
    }
    if (rows) {
        std::puts("h f t");
        for (int h = 0; h < rows; ++h)
            std::printf("%d %d %d\n", h, f[h][column], selected_t[h]);
    }
}
