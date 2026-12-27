// CN(6,2), compute all masks at first, then cache exactly the forbidden
// sets from masks 3,5,6. C++20 with assertions enabled.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error Assertions are required
#endif

namespace {
using Word = std::uint64_t;
using Heights = std::array<int, 8>;
#ifndef ZUSHI_LADDER_WORDS
#define ZUSHI_LADDER_WORDS 6
#endif
constexpr int D = 131, K = ZUSHI_LADDER_WORDS, W = K*64+2;
constexpr int early = 700, first = 1048576, block = 1024;
constexpr int H = 16777216, logT = 27, T = 1 << logT, N = H+T;

template<int L>
struct Set {
    std::array<Word, L> part{};
    void insert(int b) {
        if (b < 64*L) part[b/64] |= Word(1) << (b%64);
    }
    void suffix(int b) {
        if (b < 64*L) {
            part[b/64] |= ~Word(0) << (b%64);
            for (int i = b/64+1; i < L; ++i) part[i] = ~Word(0);
        }
    }
    bool operator==(const Set&) const = default;
};

using Line = std::array<Set<K>, W+2>;
std::array<Line, block> bans{};
std::array<std::array<short, D+1>, block> path{};


constexpr int sample = 65536;
struct Witness {
    int low = 64*K, r = -1, a, b;
    void record(int x, int y, int offset) {
        if (x != y && std::min(x,y) < low) {
            low = std::min(x,y);
            a = x; b = y; r = offset;
        }
    }
};

std::array<std::array<short, D+1>, sample> beginning;
std::array<std::array<Witness, D+1>, logT+1> witness;
std::array<int, logT+1> prefix;
constexpr int last = 75;
constexpr int known[] = {260,268,274,280,296,300,304,314,350,360,362};
std::array<int, K*64> record_length;
std::array<std::array<std::vector<int>, K*64>, last+1> high;
std::array<int, D+1> peak, gap, tail;
int stage = -1, shift;

void observe(int h, int d, int z, int b, int none) {
    int t = std::min(z, b);
    if (d > last && d != 109 && d != 131) return;
    if (t == none) ++gap[d];
    else if (t > peak[d]) peak[d] = t;
    if (h < H) return;
    if (t > tail[d]) tail[d] = t;
    if (d >= 51 && d <= last && b >= known[0] && b < K*64 &&
        h-H < record_length[b]) high[d][b].push_back(h-H);
    if (stage == 0) beginning[shift][d] = b;
    if (stage > 0) witness[stage][d].record(beginning[shift][d], b, shift);
}

template<int L>
struct Machine {
    using Cell = std::array<Set<L>, 8>;
    static constexpr int none = L*64, width = none+2;
    std::array<Cell, width+2> state{};

    template<int m>
    int height(const Cell& up, const Cell& prev, const Heights& q) const {
        int cap = none;
        if constexpr (m & 1) cap = q[m-1];
        if constexpr (m & 2) cap = std::min(cap, q[m-2]);
        for (int k = 0; k*64 < cap; ++k) {
            Word no = up[m].part[k] | prev[m].part[k];
            if constexpr (m & 1) no |= prev[m-1].part[k];
            if constexpr (m & 2) no |= up[m-2].part[k];
            if constexpr (m & 4) {
                no |= up[m-4].part[k] | prev[m-4].part[k];
                if (q[m-4]/64 == k) no |= Word(1) << (q[m-4]%64);
            }
            if (~no) {
                int b = 64*k + std::countr_zero(~no);
                return b < cap ? b : none;
            }
        }
        return none;
    }

    template<std::size_t... m>
    Heights get(const Cell& up, const Cell& prev, std::index_sequence<m...>) const {
        Heights q;
        ((q[m] = height<m>(up, prev, q)), ...);
        return q;
    }

    void step(int h) {
        Cell prev = state[1];
        std::swap(prev[1], prev[2]);
        std::swap(prev[5], prev[6]);
        for (int d = 0; d <= width; ++d) {
            const Cell& up = state[d+1];
            auto q = get(up, prev, std::make_index_sequence<8>{});
            int z = std::min(q[5], q[6]);
            if (d <= D) observe(h, d, z, q[7], none);
            if constexpr (L == K) {
                if (h >= first) {
                    Set<K> banned;
                    for (int k = 0; k < K; ++k)
                        banned.part[k] = prev[6].part[k] | up[5].part[k] |
                                         up[3].part[k] | prev[3].part[k];
                    banned.insert(q[3]);
                    banned.suffix(z);
                    int r = h % block;
                    if (h < first+block) {
                        bans[r][d] = banned;
                        if (d <= D) path[r][d] = z;
                    } else {
                        assert(bans[r][d] == banned);
                        if (d <= D) assert(path[r][d] == z);
                    }
                }
            }
            state[d] = up;
            for (int m = 0; m < 8; ++m) {
                prev[m].insert(q[m]);
                state[d][m].insert(q[m]);
            }
        }
    }
};

Machine<24> initial;
Machine<K> full, check;
Line row, saved;

void fast(int h) {
    Set<K> prev = row[1];
    const auto& banned = bans[h % block];
    for (int d = 0; d <= W; ++d) {
        const auto& up = row[d+1];
        int b = K*64;
        // The triangle inequality rules out all heights below d.
        for (int k = d/64; k < K; ++k) {
            Word yes = ~(up.part[k] | prev.part[k] | banned[d].part[k]);
            if (yes) {
                b = k*64 + std::countr_zero(yes);
                break;
            }
        }
        if (d <= last || (stage >= 0 && (d == 109 || d == 131)))
            observe(h, d, path[h % block][d], b, K*64);
        row[d] = up;
        prev.insert(b);
        row[d].insert(b);
    }
}


int compare() {
    int end = K*64;
    for (int d = 0; d <= W; ++d)
        for (int k = 0; 64*k < end; ++k) {
            Word w = row[d].part[k] ^ saved[d].part[k];
            if (w) end = std::min(end, 64*k+std::countr_zero(w));
        }
    return end;
}
// An indicator supported at sorted positions v in [0,n).
int least_period(const std::vector<int>& v, int n) {
    if (v.empty()) return 1;
    int count = int(v.size());
    while (n > 1 && count%2 == 0) {
        int m = count/2;
        for (int i = 0; i < m; ++i)
            if (v[i]+n/2 != v[i+m]) return n;
        count = m;
        n /= 2;
    }
    return n;
}

[[maybe_unused]] int period(int d) {
    int p = sample;
    while (p > 1) {
        bool same = true;
        for (int r = 0; r < p/2; ++r)
            if (std::min<int>(known[0], beginning[r][d]) !=
                std::min<int>(known[0], beginning[r+p/2][d])) same = false;
        if (!same) break;
        p /= 2;
    }
    for (int b = known[0]; b <= tail[d]; ++b)
        p = std::max(p, least_period(high[d][b], record_length[b]));
    return p;
}
} // namespace

// The higher-layer verifier reuses the initial state and update rules.
#ifndef ZUSHI_LADDER_NO_MAIN
int main() {
    for (int b = known[0]; b < K*64; ++b) {
        int i = 16;
        while (i < logT && b >= known[i-16]) ++i;
        record_length[b] = 1 << i;
    }
    for (int h = 0; h < early; ++h) initial.step(h);
    for (int d = 0; d <= W; ++d)
        for (int m = 0; m < 8; ++m)
            std::copy_n(initial.state[d][m].part.begin(), K, full.state[d][m].part.begin());
    for (int h = early; h < first+3*block; ++h) {
        if (h == first) check = full;
        full.step(h);
    }
    for (int d = 0; d <= W; ++d) {
        for (int m = 0; m < 7; ++m) {
            if (full.state[d][m] != check.state[d][m]) {
                std::fprintf(stderr,"bad lower state %d mask %d\n",d,m);
                return 1;
            }
        }
        row[d] = full.state[d][7];
    }

    for (int h = first+3*block; h < N; ++h) {
        stage = -1;
        if (h >= H) {
            if (h == H) saved = row;
            int delta = h-H;
            if (delta < sample) {
                stage = 0;
                shift = delta;
            } else {
                int k = std::bit_width(unsigned(delta))-1;
                shift = delta-(1 << k);
                if (shift < sample) stage = k;
            }
        }
        fast(h);
        int span = h+1-H;
        if (span >= sample && std::has_single_bit(unsigned(span))) {
            int i = std::countr_zero(unsigned(span));
            prefix[i] = compare();

            if (i < logT) assert(prefix[i] == known[i-16]);
            if (i > 16) assert(prefix[i] >= prefix[i-1]);
            std::printf("k %d, heights below %d", i, prefix[i]);
            if (i > 16) {
                for (int d : {109, 131}) {
                    auto w = witness[i-1][d];
                    std::printf(" d%d at %d %d/%d",d,w.r,w.a,w.b);
                }
            }
            std::puts("");
            std::fflush(stdout);
        }
    }
    for (int d = 51; d <= last; ++d) {
        std::printf("d %d, peak %d, gaps %d, tail %d",d,peak[d],gap[d],tail[d]);
        if (tail[d] < prefix[logT]) std::printf(", period %d",period(d));
        std::puts("");
        for (int r = 0; r < block; ++r) {
            int want = d%2 == 0 && d != 64 && r%2 && (r & d) ? d : K*64;
            assert(path[r][d] == want);
        }
    }
}
#endif
