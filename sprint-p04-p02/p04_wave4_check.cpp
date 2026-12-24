#include <algorithm>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <unordered_set>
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

    // 1. Check max_b |F(a, b) - b| for fixed a, separated by b < a, a <= b < 2a, b >= 2a
    std::cout << "=== 1. Deviation |F(a, b) - b| vs a (for a = 2^k and max in [2^k, 2^{k+1})) ===\n";
    for (int k = 4; k <= 12; ++k) {
        int a = 1 << k;
        int max_all = 0, max_ge_a = 0, max_ge_2a = 0, max_ge_3a = 0;
        for (int b = 0; b < N; ++b) {
            int d = std::abs(tbl.get(a, b) - b);
            max_all = std::max(max_all, d);
            if (b >= a) max_ge_a = std::max(max_ge_a, d);
            if (b >= 2 * a) max_ge_2a = std::max(max_ge_2a, d);
            if (b >= 3 * a) max_ge_3a = std::max(max_ge_3a, d);
        }
        std::cout << "  a=" << std::setw(4) << a
                  << ": max_all/a=" << std::fixed << std::setprecision(4) << (double)max_all / a
                  << ", max(b>=a)/a=" << (double)max_ge_a / a
                  << ", max(b>=2a)/a=" << (double)max_ge_2a / a
                  << ", max(b>=3a)/a=" << (double)max_ge_3a / a << "\n";
    }

    // 2. Check max_{a} |F(a, b) - b| as a function of b (for b = 0..100 and powers of 2)
    std::cout << "\n=== 2. Fixed row b: max_a |F(a, b) - a| (note: F(a, b) - a for a >= b and a < b) ===\n";
    for (int b : {1, 2, 4, 8, 9, 16, 27, 35, 37, 64, 128, 256, 512, 1024, 2048, 4096}) {
        int max_all = 0, max_a_ge_b = 0, max_a_ge_2b = 0, max_a_ge_4b = 0;
        for (int a = 0; a < N; ++a) {
            int d = std::abs(tbl.get(a, b) - a);
            max_all = std::max(max_all, d);
            if (a >= b) max_a_ge_b = std::max(max_a_ge_b, d);
            if (a >= 2 * b) max_a_ge_2b = std::max(max_a_ge_2b, d);
            if (a >= 4 * b) max_a_ge_4b = std::max(max_a_ge_4b, d);
        }
        std::cout << "  b=" << std::setw(4) << b
                  << ": max_all=" << std::setw(4) << max_all
                  << ", max(a>=b)=" << std::setw(4) << max_a_ge_b << " (" << std::fixed << std::setprecision(3) << (double)max_a_ge_b / b << "b)"
                  << ", max(a>=2b)=" << std::setw(4) << max_a_ge_2b << " (" << (double)max_a_ge_2b / b << "b)"
                  << ", max(a>=4b)=" << std::setw(4) << max_a_ge_4b << " (" << (double)max_a_ge_4b / b << "b)\n";
    }

    // 3. Test LSB indicator predicates P_{a, x, y}(n) = [F(a, 2^k n + x) == 2^k n + y] for a, x, y < 2^k!
    std::cout << "\n=== 3. LSB indicator count across ALL (a, x, y) in [0, 2^k)^3 ===\n";
    for (int k = 1; k <= 6; ++k) {
        int K = 1 << k;
        int n_max = N / K; // e.g., 16384 / 64 = 256
        std::unordered_set<uint64_t> hashes_all, hashes_n01, hashes_n2plus;
        for (int a = 0; a < K; ++a) {
            for (int x = 0; x < K; ++x) {
                // Only y that actually occurs for SOME n in [0, n_max) can yield a non-zero predicate!
                std::vector<int> ys;
                for (int n = 0; n < n_max; ++n) {
                    int val = tbl.get(a, n * K + x) - n * K;
                    if (val >= 0 && val < K) ys.push_back(val);
                }
                std::sort(ys.begin(), ys.end());
                ys.erase(std::unique(ys.begin(), ys.end()), ys.end());
                for (int y : ys) {
                    uint64_t h1 = 14695981039346656037ULL, h2 = 0x9e3779b97f4a7c15ULL;
                    uint64_t h2p1 = 14695981039346656037ULL, h2p2 = 0x9e3779b97f4a7c15ULL;
                    int b0 = (tbl.get(a, x) == y) ? 1 : 0;
                    int b1 = (tbl.get(a, K + x) == K + y) ? 1 : 0;
                    for (int n = 0; n < n_max; ++n) {
                        int bit = (tbl.get(a, n * K + x) == n * K + y) ? 1 : 0;
                        h1 ^= (uint64_t)bit; h1 *= 1099511628211ULL;
                        h2 = (h2 * 1315423911ULL) ^ ((uint64_t)bit + 0x517cc1b727220a95ULL);
                        if (n >= 2) {
                            h2p1 ^= (uint64_t)bit; h2p1 *= 1099511628211ULL;
                            h2p2 = (h2p2 * 1315423911ULL) ^ ((uint64_t)bit + 0x517cc1b727220a95ULL);
                        }
                    }
                    hashes_all.insert(h1 ^ (h2 << 1));
                    hashes_n01.insert((uint64_t)((b0 << 1) | b1));
                    hashes_n2plus.insert(h2p1 ^ (h2p2 << 1));
                }
            }
        }
        std::cout << "  k=" << k << " (2^k=" << std::setw(2) << K << ", n_max=" << std::setw(4) << n_max << "):"
                  << " distinct P_{a,x,y}=" << std::setw(6) << hashes_all.size()
                  << " (n=0,1 only=" << hashes_n01.size()
                  << ", n>=2 tail=" << hashes_n2plus.size() << ")\n";
    }

    return 0;
}
