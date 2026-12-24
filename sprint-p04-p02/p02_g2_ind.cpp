#include <algorithm>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <unordered_set>
#include <vector>

using u64 = uint64_t;

inline int g_a0(int x, int y) {
    if (x == 0 || y == 0) return 0;
    return ((x - 1) ^ (y - 1)) + 1;
}

int main() {
    const int B = 58;
    const int W = 22; // C = 4,194,304
    const int C = 1 << W;
    const int Words = (C + 2 * B + 256) / 64 + 2;

    std::vector<std::vector<int16_t>> D2(B + 1, std::vector<int16_t>(C, 0));
    std::vector<u64> row_bits((size_t)(B + 1) * Words, 0);
    std::vector<int> first_free_w(B + 1, 0);
    std::vector<u64> col_bits(Words, 0);
    std::vector<int> col_dirty;

    for (int c = 0; c < C; ++c) {
        for (int mw : col_dirty) col_bits[mw] = 0ULL;
        col_dirty.clear();
        if (c < 2) continue;

        int b_max = std::min(c, B);
        for (int b = 2; b <= b_max; ++b) {
            u64* rb = &row_bits[(size_t)b * Words];
            if (c == b) {
                int f5 = g_a0(2, b), f6 = 2 ^ b;
                rb[f5 >> 6] |= (1ULL << (f5 & 63));
                rb[f6 >> 6] |= (1ULL << (f6 & 63));
                while (rb[first_free_w[b]] == ~0ULL) ++first_free_w[b];
            }
            int f1 = g_a0(b, c), f2 = b ^ c, f3 = g_a0(2, c), f4 = 2 ^ c;
            int w0 = first_free_w[b];
            int mex = -1;
            for (int w = w0; w < Words; ++w) {
                u64 mask = rb[w] | col_bits[w];
                if ((f1 >> 6) == w) mask |= (1ULL << (f1 & 63));
                if ((f2 >> 6) == w) mask |= (1ULL << (f2 & 63));
                if ((f3 >> 6) == w) mask |= (1ULL << (f3 & 63));
                if ((f4 >> 6) == w) mask |= (1ULL << (f4 & 63));
                if (~mask != 0ULL) { mex = (w << 6) + __builtin_ctzll(~mask); break; }
            }
            D2[b][c] = (int16_t)(mex - c);
            int mw = mex >> 6;
            u64 mb = 1ULL << (mex & 63);
            rb[mw] |= mb;
            while (rb[first_free_w[b]] == ~0ULL) ++first_free_w[b];
            if (col_bits[mw] == 0ULL) col_dirty.push_back(mw);
            col_bits[mw] |= mb;
            if (c <= B && b < c) {
                D2[c][b] = (int16_t)(mex - b);
                row_bits[(size_t)c * Words + mw] |= mb;
            }
        }
    }

    std::cout << "G2(b, c) indicator counts I_{x,d}(n) on [2097152, 4194304) (k=14, step=16384, n=128..256):\n";
    for (int b : {8, 9, 10, 12, 16, 24, 32, 36, 37, 38, 39, 40, 44, 48, 52, 58}) {
        int max_abs = 0;
        for (int c = 2097152; c < C; ++c) max_abs = std::max(max_abs, (int)std::abs(D2[b][c]));
        int k = 14, step = 1 << k;
        int n_lo = 128, n_hi = 256;
        std::unordered_set<u64> ind_hashes, col_hashes;
        for (int x = max_abs; x < step - max_abs; ++x) {
            u64 ch1 = 14695981039346656037ULL, ch2 = 0x9e3779b97f4a7c15ULL;
            for (int n = n_lo; n < n_hi; ++n) {
                int v = D2[b][n * step + x] + 100;
                ch1 ^= (u64)v; ch1 *= 1099511628211ULL;
                ch2 = (ch2 * 1315423911ULL) ^ ((u64)v + 0x517cc1b727220a95ULL);
            }
            col_hashes.insert(ch1 ^ (ch2 << 1));
            for (int d = -max_abs; d <= max_abs; ++d) {
                u64 h1 = 14695981039346656037ULL, h2 = 0x9e3779b97f4a7c15ULL;
                bool any = false;
                for (int n = n_lo; n < n_hi; ++n) {
                    int bit = (D2[b][n * step + x] == d) ? 1 : 0;
                    if (bit) any = true;
                    h1 ^= (u64)bit; h1 *= 1099511628211ULL;
                    h2 = (h2 * 1315423911ULL) ^ ((u64)bit + 0x517cc1b727220a95ULL);
                }
                if (any) ind_hashes.insert(h1 ^ (h2 << 1));
            }
        }
        std::cout << "  b=" << std::setw(2) << b << " (max|D|=" << std::setw(2) << max_abs << ")"
                  << " | distinct cols(k=12): " << std::setw(5) << col_hashes.size()
                  << " | distinct I_{x,d}: " << std::setw(6) << ind_hashes.size() << "\n";
    }
    return 0;
}
