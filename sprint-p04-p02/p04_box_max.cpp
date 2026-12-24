#include <algorithm>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <vector>

using u64 = uint64_t;

int main() {
    const int N = 8192;
    const int Words = (2 * N + 63) / 64 + 2;
    std::vector<u64> row_bits((size_t)N * Words, 0);
    std::vector<int> first_free_word(N, 0);
    std::vector<int> F((size_t)N * N, 0);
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

    int running_max = 0;
    for (int a = 1; a <= 4096; ++a) {
        for (int i = 0; i < a; ++i) running_max = std::max(running_max, F[(size_t)i * N + (a - 1)]);
        if (a == 256 || a == 512 || a == 1024 || a == 1500 || a == 2048 || a == 3072 || a == 4096) {
            int bs = -1;
            for (int b = a; b < N; ++b) if (F[(size_t)a * N + b] >= b) { bs = b; break; }
            int cnt_lt_a = 0;
            for (int i = 0; i < a; ++i) if (F[(size_t)i * N + bs] < a) ++cnt_lt_a;
            std::cout << "a=" << std::setw(4) << a << ": max_{i,j<a} F=" << std::setw(4) << running_max
                      << " (" << std::fixed << std::setprecision(5) << (double)running_max / a << "a)"
                      << ", b*(a)=" << std::setw(4) << bs << " (" << (double)bs / a << "a)"
                      << ", #{i<a: F(i,b*)<a}=" << cnt_lt_a << "\n";
        }
    }
    return 0;
}
