#include <algorithm>
#include <chrono>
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

int main() {
    const int B = 84;
    const int B_STORE_LO = 72;
    const int W = 25; // C = 33,554,432
    const int C = 1 << W;
    const int Words = (C + 2 * B + 256) / 64 + 2;

    auto t0 = std::chrono::steady_clock::now();
    std::cout << "Computing G(2, b, c) for b=2.." << B << ", c=0.." << C - 1
              << " (storing b=" << B_STORE_LO << ".." << B << ")...\n";

    std::vector<std::vector<int8_t>> D2(B - B_STORE_LO + 1);
    for (int b = B_STORE_LO; b <= B; ++b) D2[b - B_STORE_LO].assign(C, 0);

    std::vector<u64> row_bits((size_t)(B + 1) * Words, 0);
    std::vector<int> first_free_w(B + 1, 0);
    std::vector<u64> col_bits(Words, 0);
    std::vector<int> col_dirty;
    col_dirty.reserve(B + 4);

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
            if (b >= B_STORE_LO) D2[b - B_STORE_LO][c] = (int8_t)(mex - c);
            int mw = mex >> 6;
            u64 mb = 1ULL << (mex & 63);
            rb[mw] |= mb;
            while (rb[first_free_w[b]] == ~0ULL) ++first_free_w[b];
            if (col_bits[mw] == 0ULL) col_dirty.push_back(mw);
            col_bits[mw] |= mb;
            if (c <= B && b < c) {
                if (c >= B_STORE_LO) D2[c - B_STORE_LO][b] = (int8_t)(mex - b);
                row_bits[(size_t)c * Words + mw] |= mb;
            }
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    std::cout << "Computed in " << std::fixed << std::setprecision(2)
              << std::chrono::duration<double>(t1 - t0).count() << "s!\n\n";

    for (int b = B_STORE_LO; b <= B; ++b) {
        const auto& arr = D2[b - B_STORE_LO];
        int period = find_period_z(arr.data(), C / 2, C);
        int onset = -1, op = -1;
        if (period != -1) {
            onset = C / 2;
            while (onset > b && arr[onset - 1] == arr[onset - 1 + period]) --onset;
            op = odd_part(period);
        }
        std::cout << "  b=" << std::setw(2) << b
                  << " | onset=" << std::setw(8) << onset
                  << " | period=" << std::setw(8) << period
                  << " | odd_part=" << std::setw(6) << op << "\n";
        std::cout.flush();
    }
    return 0;
}
