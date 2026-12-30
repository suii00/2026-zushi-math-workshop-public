// Three prescribed holes inducing exactly one edge. Build a vertex cover
// backwards from the three pegs, then check every step towards the pegs.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error "Keep assertions enabled"
#endif

using Mask = unsigned;

struct Graph {
    Mask all;
    std::array<Mask, 8> adj{};

    Mask neighbors(Mask s) const {
        Mask out = 0;
        for (; s; s &= s-1) out |= adj[std::countr_zero(s)];
        return out;
    }

    bool connected() const {
        Mask seen = 1;
        for (;;) {
            Mask more = neighbors(seen) & ~seen;
            if (!more) return seen == all;
            seen |= more;
        }
    }

    int alpha(Mask s) const {
        if (!s) return 0;
        Mask t = s & (s-1);
        return std::max(alpha(t), 1 + alpha(t & ~adj[std::countr_zero(s)]));
    }

    bool cover(Mask target, int limit) const {
        assert(std::popcount(target) <= limit);
        const Mask free = all ^ target;
        if (!(neighbors(free) & free)) return true;
        if (std::popcount(target) >= limit) return false;
        for (Mask r = target; r; r &= r-1) {
            const Mask z = r & -r;
            for (Mask q = neighbors(z) & free; q; q &= q-1) {
                const Mask y = q & -q;
                for (Mask p = neighbors(y) & free; p; p &= p-1) {
                    const Mask x = p & -p;
                    const Mask before = (target ^ z) | x | y;
                    if (!cover(before, limit)) continue;
                    assert((before & (x | y | z)) == (x | y));
                    assert((neighbors(x) & y) && (neighbors(y) & z));
                    assert(((before ^ x ^ y) | z) == target);
                    return true;
                }
            }
        }
        return false;
    }
};

int main() {
    for (int n = 3; n <= 8; ++n) {
        // 0,1,2 are holes, with only the edge 01 between them.
        Graph g{(1U << n)-1};
        g.adj[0] = 2;
        g.adj[1] = 1;
        std::vector<std::pair<int,int>> extra;
        for (int i = 3; i < n; ++i)
            for (int j = 0; j < i; ++j) extra.push_back({i, j});
        assert(extra.size() <= 25);
        const Mask total = 1U << extra.size();
        std::uint64_t connected = 0, even = 0, four = 0, six = 0;
        for (Mask m = 0; m < total; ++m) {
            // Successive reflected Gray code words differ in this one bit.
            if (m) {
                auto [i,j] = extra[std::countr_zero(m)];
                g.adj[i] ^= 1U << j;
                g.adj[j] ^= 1U << i;
            }
            if (!g.connected()) continue;
            ++connected;
            int h = g.alpha(g.all);
            if (h % 2) continue;
            ++even;
            if (h == 4) ++four;
            if (h == 6) ++six;
            assert(h <= 6);
            assert(g.cover(7, n - h/2));
        }
        std::cout << n << " " << total << " " << connected << " "
                  << even << " " << four << " " << six << '\n';
    }
}
