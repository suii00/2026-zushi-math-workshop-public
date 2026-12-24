#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <vector>

using u64 = uint64_t;

inline int g_a0(int x, int y) {
    if (x == 0 || y == 0) return 0;
    return ((x - 1) ^ (y - 1)) + 1;
}

template <typename T>
int find_period_z(const T* arr, int start, int end) {
    int L = end - start;
    std::vector<T> r(L);
    for (int i = 0; i < L; ++i) r[i] = arr[end - 1 - i];
    std::vector<int> Z(L, 0);
    int l = 0, rt = 0;
    for (int i = 1; i < L; ++i) {
        if (i <= rt) Z[i] = std::min(rt - i + 1, Z[i - l]);
        while (i + Z[i] < L && r[Z[i]] == r[i + Z[i]]) ++Z[i];
        if (i + Z[i] - 1 > rt) { l = i; rt = i + Z[i] - 1; }
        if (i <= L / 2 && Z[i] == L - i) return i;
    }
    return -1;
}

int odd_part(int n) {
    if (n <= 0) return n;
    while ((n & 1) == 0) n >>= 1;
    return n;
}

int main(int argc, char** argv) {
    const int B = (argc >= 2) ? std::stoi(argv[1]) : 80;
    const int W = (argc >= 3) ? std::stoi(argv[2]) : 21; // C = 2,097,152
    const int C = 1 << W;
    const int Words = (C + 2 * B + 256) / 64 + 2;

    auto t0 = std::chrono::steady_clock::now();
    std::cout << "Computing G(2, b, c) for b=2.." << B << ", c=0.." << C - 1 << " (Words=" << Words << ")...\n";

    // D2[b][c] = G(2, b, c) - c (as int16_t)
    std::vector<std::vector<int16_t>> D2(B + 1, std::vector<int16_t>(C, 0));
    std::vector<u64> row_bits((size_t)(B + 1) * Words, 0);
    std::vector<int> first_free_w(B + 1, 0);
    std::vector<u64> col_bits(Words, 0);
    std::vector<int> col_dirty;
    col_dirty.reserve(B + 4);

    // c outer, b inner!
    for (int c = 0; c < C; ++c) {
        for (int mw : col_dirty) col_bits[mw] = 0ULL;
        col_dirty.clear();

        if (c < 2) continue;

        int b_max = std::min(c, B);
        for (int b = 2; b <= b_max; ++b) {
            u64* rb = &row_bits[(size_t)b * Words];
            if (c == b) {
                // Initialize c'=0 (g_a0(2, b)) and c'=1 (2 ^ b) in row_bits[b]!
                int f5 = g_a0(2, b);
                int f6 = 2 ^ b;
                rb[f5 >> 6] |= (1ULL << (f5 & 63));
                rb[f6 >> 6] |= (1ULL << (f6 & 63));
                while (rb[first_free_w[b]] == ~0ULL) ++first_free_w[b];
            }
            int f1 = g_a0(b, c);
            int f2 = b ^ c;
            int f3 = g_a0(2, c);
            int f4 = 2 ^ c;
            int w0 = first_free_w[b];
            int mex = -1;
            for (int w = w0; w < Words; ++w) {
                u64 mask = rb[w] | col_bits[w];
                if ((f1 >> 6) == w) mask |= (1ULL << (f1 & 63));
                if ((f2 >> 6) == w) mask |= (1ULL << (f2 & 63));
                if ((f3 >> 6) == w) mask |= (1ULL << (f3 & 63));
                if ((f4 >> 6) == w) mask |= (1ULL << (f4 & 63));
                if (~mask != 0ULL) {
                    mex = (w << 6) + __builtin_ctzll(~mask);
                    break;
                }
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
                u64* rc = &row_bits[(size_t)c * Words];
                rc[mw] |= mb;
            }
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    std::cout << "Computed in " << std::fixed << std::setprecision(2)
              << std::chrono::duration<double>(t1 - t0).count() << "s!\n\n";

    // Verify (2, 4, c) formula for c = 18..C-1
    for (int c = 18; c < C; ++c) {
        int expected = (c % 4 == 2 || c % 4 == 3) ? 2 : -2;
        if (D2[4][c] != expected) {
            std::cerr << "MISMATCH (2,4," << c << "): got " << (c + D2[4][c]) << "\n";
            return 1;
        }
    }
    std::cout << "Verified (2,4,c) formula up to c=" << C - 1 << "!\n\n";

    int max_odd = 1;
    std::cout << "Row periods for G(2, b, c) - c (checked on [" << C/2 << ", " << C << ")):\n";
    for (int b = 2; b <= B; ++b) {
        int period = find_period_z(D2[b].data(), C / 2, C);
        int onset = -1;
        int op = -1;
        if (period != -1) {
            onset = C / 2;
            while (onset > b && D2[b][onset - 1] == D2[b][onset - 1 + period]) --onset;
            op = odd_part(period);
            max_odd = std::max(max_odd, op);
        }
        int mn = 1e9, mx = -1e9;
        for (int c = C / 2; c < C; ++c) {
            mn = std::min(mn, (int)D2[b][c]);
            mx = std::max(mx, (int)D2[b][c]);
        }
        std::cout << "  b=" << std::setw(2) << b
                  << " | onset=" << std::setw(7) << onset
                  << " | period=" << std::setw(7) << period
                  << " | odd_part=" << std::setw(5) << op
                  << " | range=[" << std::setw(4) << mn << "," << std::setw(4) << mx << "]\n";
    }
    std::cout << "\nMax odd part seen for b<=80: " << max_odd << "\n";
    return 0;
}
