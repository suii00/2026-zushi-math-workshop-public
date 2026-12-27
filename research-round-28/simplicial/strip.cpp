// Two finite return checks for Auxiliary Nim. No upper bound on the
// first argument of the extended formula is assumed in the proof.
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>

namespace {
using Word = std::uint64_t;
constexpr int width = 2048, words = 2*width/64;
constexpr int early = 1<<20, late = 1<<22, period = 3*width;
constexpr int limit = 1024;

struct State {
    std::array<Word, words> bits{};

    void add(int b) {
        assert(0 <= b && b < 2*width);
        bits[b>>6] |= Word(1) << (b&63);
    }
    int mex(const State& other, int lower) const {
        for (int k = lower>>6; k < words; ++k) {
            Word ok = ~(bits[k] | other.bits[k]);
            if (ok) return k*64 + std::countr_zero(ok);
        }
        return -1;
    }
    void advance() {
        for (int k = 0; k < words/2; ++k) {
            bits[k] = bits[k+words/2];
            bits[k+words/2] = 0;
        }
    }
    bool operator==(const State&) const = default;
};

using Border = std::array<State, width>;
Border rows{}, saved{}, first{};

bool exceptional(int b) {
    for (int x : {4, 8, 12, 16, 32, 48, 64, 128, 192, 256, 512, 768})
        if (b == x) return true;
    return false;
}

int formula(int i, int t) {
    int u = i+t+1;
    if ((i&1) || (t&1) || !(i&t)) return u;
    return u-2-(((i-2)&t) ? 0 : (t & -t));
}
} // namespace

int main() {
    long long small = 0, strip = 0, negative = 0;
    for (int c = 0; c <= late+period; c += width) {
        if (c == early) first = rows;
        if (c == early+period) {
            int same = 0;
            while (same < width && first[same] == rows[same]) ++same;
            std::printf("early prefix %d\n", same);
            assert(same >= limit);
        }
        if (c == late) saved = rows;
        if (c == late+period) {
            assert(rows == saved);
            break;
        }
        for (int t = 0; t < width; ++t) {
            State column;
            for (int i = 0; i < width; ++i) {
                int nim = i ^ t;
                column.add(nim);
                rows[i].add(nim);
                int g = column.mex(rows[i], nim);
                assert(g >= nim+1 && g <= i+t+1);
                column.add(g);
                rows[i].add(g);
                if (early <= c && c < early+period && i < limit
                    && ((i&1) || ((t&1) && !exceptional(i)))) {
                    assert(g == i+t+1);
                    ++small;
                }
                if (early <= c && c < early+period && i < limit
                    && !(i&1) && (t&1)) {
                    int d = c+i+t+1;
                    if (i < 2*(d & -d)) {
                        assert(g == i+t+1);
                        ++negative;
                    }
                }
                if (c >= late && t < limit && i >= width-t) {
                    assert(g == formula(i, t));
                    ++strip;
                }
            }
        }
        for (auto& row : rows) row.advance();
    }
    std::printf("verified %lld low, %lld negative, %lld strip\n", small, negative, strip);
}
