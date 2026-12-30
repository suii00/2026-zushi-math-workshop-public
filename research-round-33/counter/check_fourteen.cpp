// Three holes at 0, 6, 1. The independent six-set 0,...,5 is matched out.
// Each vertex has a separate bit set of required and undecided neighbors.
// Count the number of graphs represented by each certificate in base 10^9.
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

#ifdef NDEBUG
#error Assertions are required.
#endif

namespace {
using Set = unsigned;
constexpr int limit = 14;
constexpr Set bit(int i) { return 1U << i; }
constexpr Set low(Set s) { return s & -s; }
constexpr int idx(Set s) { return std::countr_zero(s); }
constexpr int size(Set s) { return std::popcount(s); }
constexpr Set inside = bit(6) - 1;
constexpr Set holes = bit(0) | bit(6) | bit(1);

struct Wide {
    // 2^76 < 10^27. Both operands of an addition have digits below 10^9.
    std::array<int, 3> w{};
    Wide& operator+=(const Wide& b) {
        int carry = 0;
        for (int i=0; i<3; ++i) {
            w[i] += b.w[i] + carry;
            carry = w[i] >= 1000000000;
            if (carry) w[i] -= 1000000000;
        }
        assert(!carry);
        return *this;
    }
    void print() const {
        int i = 2;
        while (i && !w[i]) --i;
        std::printf(" %d", w[i]);
        while (i) std::printf("%09d", w[--i]);
    }
};

struct Board {
    int n;
    Set full;
    std::array<Set, limit> edge{}, free{};
    std::array<Wide, 77> ways{};
    Wide good, bad;
    std::uint64_t turn = 0;
    std::array<std::uint64_t, bit(limit)> visited{};
    int best = 0;
    Set terminal = 0;
    struct Jump { int x, y, z; };
    std::array<Jump, limit> path{}, saved{};
    int len = 0;

    explicit Board(int order) : n(order), full(bit(n)-1) {
        assert(12 <= n && n <= limit);
        for (int i=0; i<n; ++i) {
            free[i] = full ^ bit(i);
            if (i < 6) free[i] &= ~inside;
        }
        ways[0].w[0] = 1;
        for (int k=1; k<=76; ++k) {
            ways[k] = ways[k-1];
            ways[k] += ways[k-1];
        }
    }

    void add(int i, int k) {
        assert(0 <= i && i < n && 0 <= k && k < n && i != k);
        edge[i] |= bit(k);
        edge[k] |= bit(i);
        free[i] &= ~bit(k);
        free[k] &= ~bit(i);
    }

    // Enumerate reachable positions with at least three pegs, stopping
    // as soon as a terminal is valid even if all undecided edges are added.
    void seek(Set pegs, int depth) {
        if (visited[pegs] == turn) return;
        visited[pegs] = turn;
        Set conflict = 0;
        for (Set i=pegs; i; i-=low(i))
            if (edge[idx(i)] & pegs) conflict |= low(i);
        if (!conflict) {
            int score = 0;
            for (Set i=pegs; i; i-=low(i)) score += size(free[idx(i)] & pegs);
            if (score < best) {
                terminal = pegs;
                best = score;
                len = depth;
                saved = path;
            }
            return;
        }
        if (size(pegs) == 3) return;
        for (Set targets : {inside, full ^ inside}) {
            for (Set z=targets & ~pegs; z; z-=low(z))
                for (Set y=edge[idx(z)] & conflict; y; y-=low(y))
                    for (Set x=edge[idx(y)] & pegs; x; x-=low(x)) {
                        path[depth] = {idx(x), idx(y), idx(z)};
                        seek(pegs ^ (low(x) | low(y) | low(z)), depth+1);
                        if (!best) return;
                    }
        }
    }

    // Check the whole jump sequence in the original direction.
    void certify() const {
        Set p = full ^ holes;
        for (int i=0; i<len; ++i) {
            auto [x, y, z] = saved[i];
            assert(x != y && y != z && z != x);
            assert((edge[x] & bit(y)) && (edge[y] & bit(z)));
            assert((p & bit(x)) && (p & bit(y)) && !(p & bit(z)));
            p -= bit(x) + bit(y);
            p += bit(z);
        }
        assert(p == terminal && size(p) >= 3);
        for (Set i=p; i; i-=low(i)) assert(!(edge[idx(i)] & p));
    }

    // Partition by the first present undecided edge from left to right.
    // For equal masks, deleting both orientations counts each edge once.
    void partition(Set left, Set right, int remain, bool linked) {
        auto old = free;
        int removed = 0;
        for (Set i=left; i; i-=low(i)) {
            int x = idx(i);
            for (Set j=free[x] & right; j; j-=low(j)) {
                int y = idx(j);
                assert((free[y] & bit(x)) && !(edge[x] & bit(y)));
                add(x, y);
                ++removed;
                search(remain - removed);
                edge[x] ^= bit(y);
                edge[y] ^= bit(x);
            }
        }
        assert(removed <= remain);
        if (linked) {
            assert(removed > 0);
            for (Set i=left; i; i-=low(i))
                assert(!((edge[idx(i)] | free[idx(i)]) & right));
            good += ways[remain-removed];
        } else {
            bad += ways[remain-removed];
        }
        free = old;
    }

    void search(int remain) {
        assert(0 <= remain && remain <= 76);
        Set part = 0, rest = full;
        int mincut = 77;
        while (rest) {
            Set s = low(rest);
            for (Set q=s; q;) {
                Set more = edge[idx(q)] & ~s;
                s |= more;
                q = (q - low(q)) | more;
            }
            rest ^= s;
            if (s == full) break;
            int cut = 0;
            for (Set i=s; i; i-=low(i)) cut += size(free[idx(i)] & ~s);
            if (cut < mincut) {
                mincut = cut;
                part = s;
            }
        }
        if (part) {
            partition(part, full ^ part, remain, false);
            return;
        }
        best = 153; // More than twice the number of possible edges.
        ++turn;
        assert(turn);
        seek(full ^ holes, 0);
        if (best == 153) {
            std::printf("failed at order %d", n);
            for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j)
                if (edge[i] & bit(j)) std::printf(" %d-%d", i, j);
            std::puts("");
            std::exit(1);
        }
        certify();
        if (!best) good += ways[remain];
        else partition(terminal, terminal, remain, true);
    }

    void run(int partner) {
        add(0, 6);
        add(1, 6);
        for (int i=0; i<6; ++i)
            add(i, 6 + (i == 0 ? partner : i == partner ? 0 : i));
        int m = 0;
        for (int i=0; i<n; ++i) m += size(free[i]);
        assert(m % 2 == 0);
        m /= 2;
        search(m);
        std::printf("jump %d %d %d %llu", n, partner, m,
                    static_cast<unsigned long long>(turn));
        bad.print();
        good.print();
        std::puts("");
        good += bad;
        assert(good.w == ways[m].w);
    }
};
} // namespace

int main() {
    for (int n : {12, 13, 14}) for (int j : {0, 2, 6})
        if (n >= 13 || j < 6) Board(n).run(j);
}
