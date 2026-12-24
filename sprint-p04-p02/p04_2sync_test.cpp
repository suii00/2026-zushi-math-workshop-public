#include <algorithm>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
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
                if (a == 0 && b == 0) { F[0] = 0; ra[0] |= 1ULL; continue; }
                const u64* rb = &row_bits[(size_t)b * Words];
                int forbid = a ^ b;
                int fw = forbid >> 6;
                u64 fb = 1ULL << (forbid & 63);
                int w0 = std::max(first_free_word[a], first_free_word[b]);
                int mex = -1;
                for (int w = w0; w < Words; ++w) {
                    u64 mask = ra[w] | rb[w];
                    if (w == fw) mask |= fb;
                    if (~mask != 0ULL) { mex = (w << 6) + __builtin_ctzll(~mask); break; }
                }
                F[(size_t)a * N + b] = mex;
                F[(size_t)b * N + a] = mex;
                int mw = mex >> 6;
                u64 mb = 1ULL << (mex & 63);
                row_bits[(size_t)a * Words + mw] |= mb;
                while (row_bits[(size_t)a * Words + first_free_word[a]] == ~0ULL) ++first_free_word[a];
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

    std::vector<int> bstar(10001, -1);
    for (int a = 1; a <= 10000; ++a) {
        for (int b = a; b < N; ++b) {
            if (tbl.get(a, b) >= b) { bstar[a] = b; break; }
        }
    }

    // 1. Check rational ray limits b*(u * 2^k) / 2^k for odd u in [1..31]
    std::cout << "=== b*(u * 2^k) / 2^k for odd u = 1..15 ===\n";
    for (int u = 1; u <= 15; u += 2) {
        std::cout << "  u=" << std::setw(2) << u << ":";
        for (int k = 5; k <= 13; ++k) {
            int a = u * (1 << k);
            if (a > 10000) break;
            std::cout << " k=" << k << ":" << std::fixed << std::setprecision(5) << (double)bstar[a] / (1 << k);
        }
        std::cout << "\n";
    }

    // 2. Check F(u * 2^k, 2 * u * 2^k) / 2^k for odd u = 1..15
    std::cout << "\n=== F(u * 2^k, 2 * u * 2^k) / 2^k for odd u = 1..15 ===\n";
    for (int u = 1; u <= 15; u += 2) {
        std::cout << "  u=" << std::setw(2) << u << ":";
        for (int k = 5; k <= 12; ++k) {
            int a = u * (1 << k);
            if (2 * a >= N) break;
            std::cout << " k=" << k << ":" << std::fixed << std::setprecision(5) << (double)tbl.get(a, 2 * a) / (1 << k);
        }
        std::cout << "\n";
    }

    // 3. Count distinct 2-synchronized prefix behaviors for b*(a) at (L, k)
    // A prefix is (a_hi, c_hi) where a_hi in [2^{L-1} .. 2^L - 1], and we record the partial function
    // da in [0, 2^k) -> (b*(a_hi*2^k + da) / 2^k == c_hi ? b*(...) - c_hi*2^k : -1).
    for (int L : {4, 5, 6}) {
        int k = 12 - L; // so max a is 2^{12} - 1 = 4095 <= 10000
        std::set<std::vector<int>> distinct_patches;
        int total_nonempty = 0;
        for (int a_hi = (1 << (L - 1)); a_hi < (1 << L); ++a_hi) {
            std::set<int> cs;
            for (int da = 0; da < (1 << k); ++da) {
                cs.insert(bstar[a_hi * (1 << k) + da] >> k);
            }
            for (int c_hi : cs) {
                std::vector<int> patch(1 << k, -1);
                bool any = false;
                for (int da = 0; da < (1 << k); ++da) {
                    int bs = bstar[a_hi * (1 << k) + da];
                    if ((bs >> k) == c_hi) {
                        patch[da] = bs & ((1 << k) - 1);
                        any = true;
                    }
                }
                if (any) {
                    ++total_nonempty;
                    distinct_patches.insert(patch);
                }
            }
        }
        std::cout << "\nb*(a) at L=" << L << ", k=" << k << " (a_hi in [" << (1<<(L-1)) << "," << (1<<L)-1 << "]): "
                  << "nonempty (a_hi,c_hi)=" << total_nonempty << ", distinct patches=" << distinct_patches.size() << "\n";
    }

    // 4. Same test for g_2(a) = F(a, 2a) at L=4,5,6 (max a = 8191 => 2a < 16384)
    for (int L : {4, 5, 6}) {
        int k = 12 - L;
        std::set<std::vector<int>> distinct_patches;
        int total_nonempty = 0;
        for (int a_hi = (1 << (L - 1)); a_hi < (1 << L); ++a_hi) {
            std::set<int> cs;
            for (int da = 0; da < (1 << k); ++da) {
                cs.insert(tbl.get(a_hi * (1 << k) + da, 2 * (a_hi * (1 << k) + da)) >> k);
            }
            for (int c_hi : cs) {
                std::vector<int> patch(1 << k, -1);
                bool any = false;
                for (int da = 0; da < (1 << k); ++da) {
                    int a = a_hi * (1 << k) + da;
                    int v = tbl.get(a, 2 * a);
                    if ((v >> k) == c_hi) {
                        patch[da] = v & ((1 << k) - 1);
                        any = true;
                    }
                }
                if (any) {
                    ++total_nonempty;
                    distinct_patches.insert(patch);
                }
            }
        }
        std::cout << "F(a,2a) at L=" << L << ", k=" << k << ": nonempty (a_hi,c_hi)=" << total_nonempty
                  << ", distinct patches=" << distinct_patches.size() << "\n";
    }

    return 0;
}
