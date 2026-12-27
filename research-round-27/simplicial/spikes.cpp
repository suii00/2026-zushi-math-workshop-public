// CN(6,2), masks 5,6 and the effect of mask 7 at bounded heights.
// C++20, assertions required.
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <utility>

#ifdef NDEBUG
#error Assertions are required
#endif

namespace {
using Word = std::uint64_t;
using Bits = std::array<Word, 4>;
using Cell = std::array<Bits, 8>;
using Heights = std::array<int, 8>;
constexpr int none = 256, width = none+2;
constexpr int H = 1048576, T = 196608;
using State = std::array<Cell, width+2>;

void put(Bits& set, int b) {
    if (b < none) set[b / 64] |= Word(1) << (b % 64);
}

// Each smaller mask gives either an exclusive upper bound or one forbidden b.
// Find the first b outside the union, in increasing order of words.
template<int m>
int choose(const Cell& u, const Cell& v, const Heights& q) {
    int end = none;
    if constexpr (m & 1) end = q[m-1];
    if constexpr (m & 2) if (end > q[m-2]) end = q[m-2];
    for (int k = 0; k*64 < end; ++k) {
        Word no = u[m][k] | v[m][k];
        if constexpr (m & 1) no |= v[m-1][k];
        if constexpr (m & 2) no |= u[m-2][k];
        if constexpr (m & 4) {
            no |= v[m-4][k] | u[m-4][k];
            if (q[m-4] / 64 == k) no |= Word(1) << (q[m-4] % 64);
        }
        if (~no) {
            int b = k*64 + std::countr_zero(~no);
            return b < end ? b : none;
        }
    }
    return none;
}

template<std::size_t... m>
Heights play(const Cell& u, const Cell& v, std::index_sequence<m...>) {
    Heights q;
    ((q[m] = choose<m>(u, v, q)), ...);
    return q;
}

int gap(int b, int h) {
    if (!b || b % 2) return -1;
    if (std::has_single_bit(unsigned(b))) {
        constexpr int d[] = {0, 2, 3, 4, 5, 7, 8, 9};
        return (h+1) % (2*b) ? -1 : d[std::countr_zero(unsigned(b))];
    }
    if (b == 12 || b == 48) return h%4 == 3 && (h & b) ? b-1 : -1;
    if (b == 192) {
        if (95 <= h && h <= 127 && h%4 == 3) return 163-(h-95)/2;
        if (h == 147) return 128;
        if (((148 <= h && h <= 164) || (212 <= h && h <= 230)) && h%2 == 0)
            return 109;
        if (((159 <= h && h <= 191) || 227 <= h) && h%4 == 3) return 131;
        if (211 <= h && h <= 225 && h%2) return 113;
        return -1;
    }
    return h%2 && (h & b) ? b : -1;
}

using Predictions = std::array<std::array<int, width+1>, none>;
Predictions paths() {
    Predictions a;
    for (int r = 0; r < none; ++r) {
        a[r].fill(none);
        for (int b = 0; b < none; ++b) {
            int d = gap(b, r);
            if (d < 0) continue;
            assert(d <= b && a[r][d] == none);
            a[r][d] = b;
        }
    }
    return a;
}
} // namespace

int main() {
    State current{}, saved{};
    const auto expected = paths();
    int appears[none]{};
    for (int h = 0; h < H+T; ++h) {
        if (h == H) saved = current;
        Cell v = current[1];
        std::swap(v[1], v[2]);
        std::swap(v[5], v[6]);
        for (int d = 0; d <= width; ++d) {
            const Cell& u = current[d+1];
            const auto q = play(u, v, std::make_index_sequence<8>{});
            current[d] = u;
            for (int m = 0; m < 8; ++m) {
                put(v[m], q[m]);
                put(current[d][m], q[m]);
            }
            if (h < H) continue;
            int r = h % none;
            assert(q[5] == none && q[6] == expected[r][d]);
            if (q[6] == none) continue;
            assert(q[7] == none || q[7] < q[6]);
            if (q[6] != 192) {
                bool earlier = std::has_single_bit(unsigned(q[6])) && q[6] >= 8;
                assert((q[7] != none) == earlier);
            } else {
                appears[r] += q[7] != none;
                if (r == 247) assert(q[7] == (h/256%128 == 91 ? 188 : none));
            }
        }
    }
    assert(current == saved);
    std::printf("states at %d and %d equal, checked %d pairs\n", H, H+T, T*(width+1));
    int rows = 0, even = 0;
    for (int r = 0; r < none; ++r) {
        if (gap(192, r) < 0) continue;
        ++rows;
        even += r%2 == 0;
        int count = (r == 191 || r == 223 || r == 255) ? 768 :
                    r == 239 ? 228 : r == 247 ? 6 : r == 251 ? 66 : 0;
        assert(appears[r] == count);
        if (count) std::printf("r=%d d=%d f exists %d/768\n", r, gap(192,r), count);
    }
    assert(rows == 54 && even == 19);
    std::printf("b=192 rows %d, even %d, r=247 only k=91 mod 128 gives f=188\n",
                rows, even);
}
