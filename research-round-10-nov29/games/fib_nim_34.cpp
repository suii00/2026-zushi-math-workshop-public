// Problem 03: Fast push-based Global Fibonacci Nim DP up to max heap M=1000.
// Cross-checks m<=60 against Round 9 (39,711 triples) and classifies all (3,4,c) for 0<=c<=1000.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

static inline size_t idx3(int a, int b, int c) {
    return static_cast<size_t>(c) * (c + 1) * (c + 2) / 6 +
           static_cast<size_t>(b) * (b + 1) / 2 + a;
}

int main() {
    const int M = 1000;
    const uint16_t INF = 2 * M + 10;
    const size_t N = idx3(0, 0, M + 1);

    // For each unordered sorted pair (u<=v), store its unique P-completion r >= v (if <= M),
    // or wait: a P-position (p<=q<=r) means ANY (u,v,x) where two of {u,v,x} are p,q and third > r
    // has a direct P-move of size (third - r)! Wait: even if x < r, (p,q,r) only receives moves from larger!
    // What if a P-position is (p,q,r) with p<=q<=r and we query (r, q, x) with x > p?
    // That's covered if we store for EVERY unordered pair (u <= v) the list of P-positions containing {u, v},
    // i.e., push from EVERY P-position (a<=b<=c) to:
    //   - (a, b, x) for c < x <= M (take = x - c)
    //   - sorted(a, c, x) for b < x <= M (take = x - b)
    //   - sorted(b, c, x) for a < x <= M (take = x - a)!
    // How many P-positions exist up to M=1000? At most M^2/2 ~ 500,000! Wait: 500,000 * 500 = 2.5e8 ops (~0.2s)!
    // AND for finite-threshold positions (3 <= thresh < INF), push to:
    //   - sorted(a, b, c + t) for 1 <= t <= min(M - c, (W - 1) / 2)
    //   - sorted(a, b + t, c) for 1 <= t <= min(M - b, (W - 1) / 2)
    //   - sorted(a + t, b, c) for 1 <= t <= min(M - a, (W - 1) / 2)!
    // Because we iterate (c, b, a) in increasing order of (c, b, a) — wait:
    // Moving (a, b, c) -> (a + t, b, c) increases c ONLY IF a + t > c, and in all cases STRICTLY increases
    // the sorted triple in (c, b, a) lexicographic order!!
    // WAIT A SECOND!
    // Let's verify: if y = (a, b, c) with a <= b <= c, and we replace ONE coordinate by x + t (t >= 1)
    // and re-sort to y' = (a', b', c'), then:
    //   c' >= c, and if c' == c then b' >= b, and if b' == b then a' > a!
    // So y' ALWAYS comes STRICTLY AFTER y in (c, b, a) lexicographic order!!
    // Therefore forward push-DP in (c, b, a) order computes the EXACT SAME table in O(1) amortized!
    std::vector<uint16_t> best(N, INF);
    std::vector<uint8_t> has_static(N, 0);

    auto push_move = [&](int x0, int x1, int x2, uint16_t take, bool is_p) {
        if (x0 > x1) std::swap(x0, x1);
        if (x1 > x2) std::swap(x1, x2);
        if (x0 > x1) std::swap(x0, x1);
        size_t id = idx3(x0, x1, x2);
        if (is_p) has_static[id] = 1;
        if (take < best[id]) best[id] = take;
    };

    struct Info34 {
        int c;
        bool is_p, has_direct_p;
        int min_win_take;
    };
    std::vector<Info34> info34;
    int p60 = 0, dir60 = 0, cap60 = 0;

    for (int c = 0; c <= M; ++c) {
        for (int b = 0; b <= c; ++b) {
            for (int a = 0; a <= b; ++a) {
                size_t id = idx3(a, b, c);
                uint16_t W = best[id];
                bool is_p = (W == INF);
                if (c <= 60) {
                    if (is_p) ++p60;
                    else if (has_static[id]) ++dir60;
                    else ++cap60;
                }
                if ((a == 3 && b == 4) || (a == 3 && c == 4) || (b == 3 && c == 4)) {
                    int cv = (a == 3 && b == 4) ? c : ((a == 3 && c == 4) ? b : a);
                    info34.push_back({cv, is_p, has_static[id] != 0, W});
                }
                if (W >= 3) {
                    int max_t = is_p ? M : static_cast<int>((W - 1) / 2);
                    // Increase c by t
                    for (int t = 1; t <= std::min(max_t, M - c); ++t)
                        push_move(a, b, c + t, t, is_p);
                    // Increase b by t (skip if b == c to avoid duplicate? No harm, min is idempotent)
                    if (b < c || true) {
                        for (int t = 1; t <= std::min(max_t, M - b); ++t)
                            push_move(a, b + t, c, t, is_p);
                    }
                    for (int t = 1; t <= std::min(max_t, M - a); ++t)
                        push_move(a + t, b, c, t, is_p);
                }
            }
        }
    }

    std::cout << "Cross-check m<=60: P=" << p60 << " direct_P=" << dir60
              << " requires_cap=" << cap60 << " total=" << (p60 + dir60 + cap60) << "\n";

    std::sort(info34.begin(), info34.end(), [](const Info34& x, const Info34& y) { return x.c < y.c; });
    int p34 = 0, d34 = 0, c34 = 0;
    std::vector<int> take_hist(30, 0);
    std::vector<std::pair<int,int>> direct_list, cap_head, cap_tail;
    int max_k = 0;
    for (const auto& it : info34) {
        if (it.is_p) ++p34;
        else if (it.has_direct_p) { ++d34; direct_list.push_back({it.c, it.min_win_take}); }
        else {
            ++c34;
            if (cap_head.size() < 20) cap_head.push_back({it.c, it.min_win_take});
            cap_tail.push_back({it.c, it.min_win_take});
            if (cap_tail.size() > 15) cap_tail.erase(cap_tail.begin());
        }
        if (!it.is_p) {
            max_k = std::max(max_k, it.min_win_take);
            if (it.min_win_take < 30) take_hist[it.min_win_take]++;
        }
    }
    std::cout << "(3,4,c) for 0<=c<=" << M << ": P=" << p34 << " direct_P=" << d34
              << " requires_cap=" << c34 << " max_min_take=" << max_k << "\n";
    std::cout << "All direct_P c values (" << direct_list.size() << "):";
    for (auto [cv, k] : direct_list) std::cout << " " << cv << "(k=" << k << ")";
    std::cout << "\n";
    for (int k = 1; k < 30; ++k) if (take_hist[k]) std::cout << "  k*=" << k << ": " << take_hist[k] << " values\n";
    std::cout << "First 20 requires_cap:";
    for (auto [cv, k] : cap_head) std::cout << " " << cv << "(k=" << k << ")";
    std::cout << "\nLast 15 requires_cap:";
    for (auto [cv, k] : cap_tail) std::cout << " " << cv << "(k=" << k << ")";
    std::cout << "\n";
    return 0;
}
