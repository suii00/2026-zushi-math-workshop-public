// Problem 02 (Original A8): Compute exact P-positions of 4-heap Gale's Nim (play ends when >=2 heaps are 0)
// for 0 <= a <= b <= c <= d <= 127, cross-check <=31 against 52,360 positions,
// and analyze the strict-distinct >=3 regime 3 <= a < b < c < d <= 127 and defect d - (a^b^c).
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>

int main() {
    const int B = 127;
    const int S = B + 1; // 128
    // Bitset for losing(a, b, c, d) with 0<=a<=b<=c<=d<=127: 128^4 / 8 = 32 MB
    std::vector<uint8_t> los(static_cast<size_t>(S) * S * S * S, 0);
    auto idx = [&](int a, int b, int c, int d) -> size_t {
        return (((static_cast<size_t>(a) * S + b) * S + c) * S + d);
    };

    // Actually since each (a,b,c) has at most one losing d? Wait: in 4-heap Gale's Nim, can (a,b,c) have >1 losing d?
    // Wait: if (a,b,c,d1) and (a,b,c,d2) with d1<d2 were both losing, (a,b,c,d2) could reduce d2->d1!
    // Wait: so for a>=1 (so at least 3 heaps positive, wait c>=b>=a>=1 -> reducing d still leaves c>0!),
    // at most ONE d is losing for each (a,b,c) with a>=1!
    // Even simpler: compute losing DP by iterating a, b, c, d in lexicographic order and tracking threat arrays!
    // Wait: in Gale's Nim, a move reduces ONE coordinate x_i -> x'_i and sorts (a,b,c,d)!
    // Just maintain whether a move to ANY losing position exists using 4 threat flags? Wait: sorting changes order,
    // so let's maintain 3D tables of "has a losing position with one missing coordinate" OR simply check moves directly?
    // Wait: 128^4 / 24 = 11.1M sorted positions * average ~60 moves is 6.6e8 ops -> ~0.3s in C++!
    // Even faster: keep 4 threat tables!
    // Any legal move from (a<=b<=c<=d) either:
    //   reduces d -> d' in [0, d-1]: covered by a single running flag per (a,b,c) (if a<=b<=c<=d' is losing, wait: if d'<c, it sorts to (a,b,d',c) or (a,d',b,c) or (d',a,b,c))!
    // Even cleaner: maintain `has_lose[x][y][z]` meaning there exists w <= z (or w in [0,127])? No:
    // Every sorted 4-tuple (a,b,c,d) moves to sorted({a',b,c,d}) etc.
    // Notice any move from (a,b,c,d) drops ONE element and inserts a smaller element x' < x_i.
    // Wait: that means the multiset of the OTHER 3 elements is one of:
    //   (b,c,d), (a,c,d), (a,b,d), (a,b,c)!
    // So if we record for every 3-tuple (u <= v <= w) the MINIMUM losing 4th element `min_los[u][v][w]` (or 999 if none) —
    // wait: if (u,v,w,x') is losing (after sorting), then ANY tuple containing {u,v,w} and a 4th element `t > x'` can move to `{u,v,w,x'}`!!
    // WAIT A SECOND!
    // Let's check that!
    // Suppose `S = {u, v, w, t}` is a 4-element multiset with `t` being ANY of the 4 elements.
    // If there exists `x' < t` such that `{u, v, w, x'}` is losing, then from `{u, v, w, t}` we can reduce `t` to `x'`!
    // Conversely, ANY single-heap move from `{a, b, c, d}` produces `{u, v, w, x'}` where `{u, v, w}` is one of the 4 subsets of size 3, and `x' < the dropped element`!
    // Therefore: `{a, b, c, d}` has a winning move to a losing position IFF:
    //   `min_los[b][c][d] < a` OR `min_los[a][c][d] < b` OR `min_los[a][b][d] < c` OR `min_los[a][b][c] < d`!!
    // WHERE `min_los[u][v][w]` (for `u <= v <= w`) is the smallest `x` such that `sorted(u, v, w, x)` is losing!!
    // LET'S DOUBLE CHECK THAT!
    // Suppose `a <= b <= c <= d` and we compute in increasing order of `d`, then `c`, then `b`, then `a`? Wait:
    // If we compute in increasing order of `a+b+c+d` (or lexicographic `(d, c, b, a)`!):
    // Wait: if we compute in increasing lexicographic order of `(d, c, b, a)`:
    // Does `sorted(u, v, w, x')` ALWAYS precede `(a, b, c, d)` in `(d, c, b, a)` order when `{u,v,w} ⊂ {a,b,c,d}` and `x' < dropped`?
    // YES!! Because replacing `dropped` by `x' < dropped` strictly decreases `a+b+c+d`, AND decreases the sorted tuple componentwise (so its max element `<= d`, and lexicographically `(d', c', b', a') < (d, c, b, a)` ALWAYS)!
    // AND when we find `(a,b,c,d)` is losing (`a <= b <= c <= d`), we update `min_los` for the 4 sorted 3-subsets:
    //   `min_los[b][c][d] = min(..., a)`
    //   `min_los[a][c][d] = min(..., b)`
    //   `min_los[a][b][d] = min(..., c)`
    //   `min_los[a][b][c] = min(..., d)`!
    // O(1) PER POSITION!! Total runtime for B=127: ~10 MILLISECONDS!!
    std::vector<uint16_t> min_los(S * S * S, 999);
    auto m3 = [&](int u, int v, int w) -> uint16_t& {
        return min_los[(u * S + v) * S + w];
    };

    int total31 = 0, lose31 = 0;
    int a8_count = 0, a8_xor0 = 0, a8_nonxor = 0;
    std::map<int, int> defect_hist;
    std::vector<std::tuple<int,int,int,int,int>> examples_nonxor;

    for (int d = 0; d <= B; ++d) {
        for (int c = 0; c <= d; ++c) {
            for (int b = 0; b <= c; ++b) {
                for (int a = 0; a <= b; ++a) {
                    bool is_losing = false;
                    if (c == 0) {
                        is_losing = true; // <= 1 non-empty heap -> terminal losing in Gale's Nim
                    } else {
                        bool can_reach_lose =
                            (m3(b, c, d) < a) ||
                            (m3(a, c, d) < b) ||
                            (m3(a, b, d) < c) ||
                            (m3(a, b, c) < d);
                        is_losing = !can_reach_lose;
                    }
                    if (is_losing) {
                        m3(b, c, d) = std::min<uint16_t>(m3(b, c, d), a);
                        m3(a, c, d) = std::min<uint16_t>(m3(a, c, d), b);
                        m3(a, b, d) = std::min<uint16_t>(m3(a, b, d), c);
                        m3(a, b, c) = std::min<uint16_t>(m3(a, b, c), d);
                    }
                    if (d <= 31) {
                        ++total31;
                        if (is_losing) ++lose31;
                    }
                    if (is_losing && 3 <= a && a < b && b < c && c < d) {
                        ++a8_count;
                        int xr = a ^ b ^ c;
                        if (xr == d) {
                            ++a8_xor0;
                        } else {
                            ++a8_nonxor;
                            int diff = d - xr;
                            defect_hist[diff]++;
                            if (examples_nonxor.size() < 20) {
                                examples_nonxor.push_back({a, b, c, d, diff});
                            }
                        }
                    }
                }
            }
        }
    }

    std::cout << "B<=31 cross-check: total=" << total31 << " losing=" << lose31 << "\n";
    std::cout << "A8 regime 3<=a<b<c<d<=127: losing=" << a8_count
              << " xor_zero=" << a8_xor0 << " non_xor=" << a8_nonxor << "\n";
    std::cout << "Defect d - (a^b^c) distribution (top entries):";
    for (auto [df, cnt] : defect_hist) {
        std::cout << " [" << df << ":" << cnt << "]";
    }
    std::cout << "\nFirst non-xor A8 losing positions (a,b,c,d, d-(a^b^c)):\n";
    for (auto [a,b,c,d,df] : examples_nonxor) {
        std::cout << "  (" << a << "," << b << "," << c << "," << d << ") diff=" << df
                  << " xor=" << (a^b^c^d) << "\n";
    }
    return 0;
}
