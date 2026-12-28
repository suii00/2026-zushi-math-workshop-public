// Auxiliary Nim return, inverse formula at the seam and a five-heap test.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>

namespace {
using Word = std::uint64_t;
constexpr int width = 2048, words = 2*width/64;
constexpr int late = 1<<22, period = 3*width;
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
Border rows{}, saved{};

int formula(int i, int t) {
    int u = i+t+1;
    if ((i&1) || (t&1) || !(i&t)) return u;
    return u-2-(((i-2)&t) ? 0 : (t & -t));
}
short delta[period][width]{};

void table() {
    for (int c = 0; c <= late+period; c += width) {
        if (c == late) saved = rows;
        if (c == late+period) {
            assert(rows == saved);
            break;
        }
        for (int t = 0; t < width; ++t) {
            State column;
            for (int i = 0; i < width; ++i) {
                int nim = i^t;
                column.add(nim);
                rows[i].add(nim);
                int g = column.mex(rows[i],nim);
                assert(g >= nim+1 && g <= i+t+1);
                column.add(g);
                rows[i].add(g);
                if (c >= late) delta[c+t-late][i] = short(g-t);
            }
        }
        for (auto& row : rows) row.advance();
    }
}

int G(int i, int x) {
    assert(0 <= i && i < width && x >= late);
    return x+delta[(x-late)%period][i];
}

void seam() {
    int total = 0;
    for (int c = late+2*width; c <= late+4*width; c += width)
        for (int t = 0; t < limit; ++t)
            for (int i = width-t; i < width; ++i) {
                int j = c-1-formula(i,t);
                assert(G(i,j) == c-1-t);
                ++total;
            }
    std::printf("inverse seam %d\n",total);
}

void middle() {
    int total = 0;
    for (int d = 1; d < width; d += 2) {
        int n = 0;
        for (int h = late+period; h < late+2*period; ++h) {
            if (G(d-1,h) == h+d || G(d-1,h-d) == h) continue;
            assert(d+1 < width);
            assert(G(d+1,h) >= h+d);
            ++n;
        }
        if (n) std::printf("both deficits d=%d count %d\n",d,n);
        total += n;
    }
    std::printf("middle %d\n",total);
}

void lower() {
    int total = 0, bad = 0;
    for (int x = 3; x < width; x += 2) {
        int n = 0;
        for (int c = late+2*width; c <= late+4*width; c += width)
            for (int r = 2; r < x; r += 2) {
                int y = c-r;
                assert(G(x-1,y) < y+x);
                if (G(x-1,y-x) != y) {
                    assert(x == 13 || x == 49 || x == 193 || x == 769);
                    ++n;
                }
                ++total;
            }
        if (n) std::printf("inverse exceptions x=%d count %d\n",x,n);
        bad += n;
    }
    std::printf("lower %d exceptions %d\n",total,bad);
    for (int c = late+2*width; c <= late+4*width; c += width) {
        int y = c-6;
        assert(G(12,y-13) == y-4);
        assert(G(12,y-26) == y-13);
    }
}
} // namespace

int main() {
    table();
    seam();
    middle();
    lower();
}
