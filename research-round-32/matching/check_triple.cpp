// Three prescribed holes. Use only present edges for jumps and branch on
// optional edges which would spoil independence at the end. See Four.md.
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>

using Mask = std::uint64_t;
constexpr int limit = 13, holes = 1 + 2 + 64;
constexpr Mask fail = ~Mask{0};
struct Jump {
    int from, mid, to;
};
struct Counts {
    Mask cuts = 0, closed = 0, splits = 0, disconnected = 0, covered = 0;
};

struct Board {
    int n, full;
    std::array<std::array<Mask, limit>, limit> edge{};
    std::array<Mask, 1 << limit> inside{}, cut{}, memo{};
    std::array<Jump, 1 << limit> steps{};
    std::array<int, limit> adj{};
    Mask all, required = 0, allowed = 0;
    Counts count;

    explicit Board(int size) : n(size), full((1 << n) - 1) {
        assert(n == 12 || n == 13);
        Mask next = 1;
        for (int j=6; j<n; ++j) for (int i=0; i<j; ++i) {
            edge[i][j] = edge[j][i] = next;
            for (int p=1; p<=full; ++p) {
                int k = ((p>>i)&1) + ((p>>j)&1);
                if (k == 2) inside[p] |= next;
                if (k == 1) cut[p] |= next;
            }
            next <<= 1;
        }
        assert(next == (Mask{1} << (n == 12 ? 51 : 63)));
        all = next-1;
    }

    static int vertex(int set) {
        assert(set);
        return std::countr_zero(static_cast<unsigned>(set));
    }

    // A return value is the set of optional edges among the final pegs.
    // fail means no terminal with at least three pegs has been found.
    Mask play(int p) {
        Mask& best = memo[p];
        if (best != fail-1) return best;
        if (!(inside[p] & required)) return best = inside[p] & allowed;
        best = fail;
        if (std::popcount(static_cast<unsigned>(p)) == 3) return best;
        for (int mid=p; mid; mid &= mid-1) {
            int i = vertex(mid);
            for (int u=p & adj[i]; u; u &= u-1)
                for (int w=~p & adj[i]; w; w &= w-1) {
                    int next = p ^ (1<<i) ^ (u & -u) ^ (w & -w);
                    Mask x = play(next);
                    if (std::popcount(x) < std::popcount(best)) {
                        steps[p] = {vertex(u), i, vertex(w)};
                        best = x;
                        if (!x) return 0;
                    }
                }
        }
        return best;
    }

    // Replay from the vertex cover to the three prescribed positions.
    // This checks the witness independently of the score recurrence.
    void replay(Mask excluded) const {
        int p = full ^ holes;
        std::array<Jump, limit> path{};
        int k = 0;
        while (inside[p] & required) {
            assert(k < n-6);
            auto [u,v,w] = path[k++] = steps[p];
            assert(u != v && u != w && v != w);
            assert((edge[u][v] & required) && (edge[v][w] & required));
            p ^= (1<<u) | (1<<v) | (1<<w);
        }
        std::array<bool, limit> cover{};
        int size = 0;
        for (int j=0; j<n; ++j) {
            cover[j] = !(p & (1<<j));
            size += cover[j];
            for (int i=0; i<j; ++i)
                if (edge[i][j] & allowed & ~excluded) assert(cover[i] || cover[j]);
        }
        assert(size == k+3 && size <= n-3);
        while (k) {
            auto [u,v,w] = path[--k];
            assert(cover[u] && cover[v] && !cover[w]);
            cover[u] = cover[v] = false;
            cover[w] = true;
        }
        for (int i=0; i<n; ++i) assert(cover[i] == (i==0 || i==1 || i==6));
    }

    void check(Mask lo, Mask hi) {
        assert((lo & hi) == lo);
        for (int i=0; i<n; ++i) {
            adj[i] = 0;
            for (int j=0; j<n; ++j) if (lo & edge[i][j]) adj[i] |= 1<<j;
        }
        int reached = 1;
        for (int queue=1; queue;) {
            int more = adj[vertex(queue)] & ~reached;
            reached |= more;
            queue = (queue & (queue-1)) | more;
        }
        Mask split;
        if (reached != full) {
            ++count.cuts;
            split = cut[reached] & hi;
        } else {
            required = lo;
            allowed = hi;
            memo.fill(fail-1);
            split = play(full ^ holes);
            assert(split != fail);
            replay(split);
            if (split) ++count.splits;
            else ++count.closed;
        }
        assert((split & lo) == 0 && (split & hi) == split);
        // The case with none of the split edges present is either disconnected
        // or covered by the witness. Count all its remaining free choices.
        Mask ways = Mask{1} << std::popcount(hi & ~lo & ~split);
        if (reached == full) count.covered += ways;
        else count.disconnected += ways;
        // Split the remaining graphs by their first present edge in split.
        while (split) {
            Mask e = split & -split;
            check(lo | e, hi);
            hi ^= e;
            split ^= e;
        }
    }

    void run(int partner) {
        Mask lo = edge[0][6] | edge[1][6];
        for (int i=0; i<6; ++i) {
            int j = (i==0 ? partner : i==partner ? 0 : i);
            lo |= edge[i][6+j];
        }
        count = {};
        check(lo, all);
        assert(count.disconnected + count.covered == (Mask{1} << std::popcount(all ^ lo)));
        std::cout << "path " << n << ' ' << partner << ' ' << count.cuts << ' '
                  << count.closed << ' ' << count.splits << ' ' << count.disconnected
                  << ' ' << count.covered << '\n';
    }
};

int main() {
#ifdef NDEBUG
#error Assertions are required.
#endif
    for (int n : {12,13}) {
        Board board(n);
        board.run(0);
        board.run(2);
        if (n == 13) board.run(6);
    }
}
