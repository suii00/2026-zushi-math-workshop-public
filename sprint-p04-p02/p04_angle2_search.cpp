#include <algorithm>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <set>
#include <vector>

using u64 = uint64_t;

struct P04Table {
    int N, Words;
    std::vector<int> F;
    explicit P04Table(int n) : N(n), Words((2 * n + 63) / 64 + 2), F((size_t)n * n, 0) {
        std::vector<u64> row_bits((size_t)n * Words, 0);
        std::vector<int> first_free_word(n, 0);
        for (int a = 0; a < N; ++a) {
            u64* ra = &row_bits[(size_t)a * Words];
            for (int b = a; b < N; ++b) {
                int mex = 0;
                if (a != 0 || b != 0) {
                    const u64* rb = &row_bits[(size_t)b * Words];
                    int forbid = a ^ b;
                    int fw = forbid >> 6;
                    u64 fb = 1ULL << (forbid & 63);
                    int w0 = std::max(first_free_word[a], first_free_word[b]);
                    for (int w = w0; w < Words; ++w) {
                        u64 mask = ra[w] | rb[w];
                        if (w == fw) mask |= fb;
                        if (~mask != 0ULL) { mex = (w << 6) + __builtin_ctzll(~mask); break; }
                    }
                }
                F[(size_t)a * N + b] = F[(size_t)b * N + a] = mex;
                int mw = mex >> 6;
                u64 mb = 1ULL << (mex & 63);
                ra[mw] |= mb;
                while (ra[first_free_word[a]] == ~0ULL) ++first_free_word[a];
                if (b != a) {
                    row_bits[(size_t)b * Words + mw] |= mb;
                    while (row_bits[(size_t)b * Words + first_free_word[b]] == ~0ULL) ++first_free_word[b];
                }
            }
        }
    }
    int get(int a, int b) const { return F[(size_t)a * N + b]; }
};

int main() {
    const int N = 16384;
    P04Table tbl(N);

    // 1. Check F(2^k, 2^m) - 2^m for 0 <= k < m <= 13
    std::cout << "=== F(2^k, 2^m) - 2^m ===\n";
    for (int k = 0; k <= 12; ++k) {
        std::cout << "k=" << std::setw(2) << k << " (" << std::setw(4) << (1<<k) << "):";
        for (int m = k + 1; m <= 13; ++m) {
            int f = tbl.get(1 << k, 1 << m);
            std::cout << " m" << m << ":" << (f - (1 << m));
        }
        std::cout << "\n";
    }

    // 2. Check F(2^k, i * 2^k) - i * 2^k for i = 3..20 at k = 7, 8, 9
    std::cout << "\n=== (F(2^k, i * 2^k) - i * 2^k) / 2^k for i = 3..15 ===\n";
    for (int i = 3; i <= 15; ++i) {
        std::cout << "  i=" << std::setw(2) << i << ":";
        for (int k = 6; k <= 9; ++k) {
            if (i * (1 << k) >= N) continue;
            int f = tbl.get(1 << k, i * (1 << k));
            std::cout << " k=" << k << ":" << std::fixed << std::setprecision(5)
                      << (double)(f - i * (1 << k)) / (1 << k);
        }
        std::cout << "\n";
    }

    // 3. Check 2D Myhill-Nerode patches on (a_hi, b_hi, c_hi) at L=4, k=4 (so values < 256, 2^k = 16)
    //Wait: a_hi in [8..15], b_hi in [8..15] (or [8..31] with L=5).
    // For each (a_hi, b_hi) in [8..15] x [8..15], find all c_hi hit by F(a_hi*16 + da, b_hi*16 + db) / 16.
    {
        int k = 6; // suffix length 6 (64x64)
        int S = 1 << k;
        std::set<std::vector<int>> distinct_2d;
        int total_triples = 0;
        for (int a_hi = 8; a_hi <= 15; ++a_hi) {
            for (int b_hi = a_hi; b_hi <= 15; ++b_hi) {
                std::set<int> cs;
                for (int da = 0; da < S; ++da)
                    for (int db = 0; db < S; ++db)
                        cs.insert(tbl.get(a_hi * S + da, b_hi * S + db) >> k);
                for (int c_hi : cs) {
                    std::vector<int> patch(S * S, -1);
                    for (int da = 0; da < S; ++da) {
                        for (int db = 0; db < S; ++db) {
                            int v = tbl.get(a_hi * S + da, b_hi * S + db);
                            if ((v >> k) == c_hi) patch[da * S + db] = v & (S - 1);
                        }
                    }
                    ++total_triples;
                    distinct_2d.insert(patch);
                }
            }
        }
        std::cout << "\n2D MN patches for (a_hi, b_hi) in [8..15]^2 at k=" << k
                  << ": total valid triples=" << total_triples << ", distinct=" << distinct_2d.size() << "\n";
    }

    // 4. Check F(2^k - 1, 2^m - 1) - 2^m for k < m <= 13
    std::cout << "\n=== F(2^k - 1, 2^m - 1) - 2^m ===\n";
    for (int k = 2; k <= 12; ++k) {
        std::cout << "k=" << std::setw(2) << k << " (" << std::setw(4) << ((1<<k)-1) << "):";
        for (int m = k + 1; m <= 13; ++m) {
            int f = tbl.get((1 << k) - 1, (1 << m) - 1);
            std::cout << " m" << m << ":" << (f - (1 << m));
        }
        std::cout << "\n";
    }

    return 0;
}
