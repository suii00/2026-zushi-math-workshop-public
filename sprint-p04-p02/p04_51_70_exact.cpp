#include <algorithm>
#include <array>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_set>
#include <vector>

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

int main() {
    const int B = 70;
    const int A = 28000000; // 28M
    std::cout << "Computing exact P04 rows 0.." << B << " up to A=" << A << "...\n";

    std::vector<std::vector<int16_t>> small_D(B + 1, std::vector<int16_t>(B + 1, 0));
    std::vector<std::array<uint64_t, 4>> col_mask(A, {0ULL, 0ULL, 0ULL, 0ULL});
    std::vector<int16_t> cur_row(A, 0);
    std::vector<uint32_t> used(A + 512, 0);
    uint32_t stamp = 1;

    const int k = 10;
    const int step = 1 << k; // 1024

    for (int b = 0; b <= B; ++b) {
        ++stamp;
        int min_free = 0;
        for (int a = 0; a < b; ++a) {
            int val = b + (int)small_D[a][b];
            cur_row[a] = (int16_t)(val - a);
            small_D[b][a] = cur_row[a];
            used[val] = stamp;
            while (used[min_free] == stamp) ++min_free;
            int idx = cur_row[a] + 128;
            col_mask[a][idx >> 6] |= (1ULL << (idx & 63));
        }
        for (int a = b; a < A; ++a) {
            if (a == 0 && b == 0) {
                cur_row[0] = 0; small_D[0][0] = 0; used[0] = stamp; min_free = 1;
                col_mask[0][128 >> 6] |= (1ULL << (128 & 63));
                continue;
            }
            int cand = min_free;
            const auto& cm = col_mask[a];
            int forbid = a ^ b;
            while (true) {
                if (used[cand] == stamp || cand == forbid) { ++cand; continue; }
                int idx = (cand - a) + 128;
                if ((cm[idx >> 6] >> (idx & 63)) & 1ULL) { ++cand; continue; }
                break;
            }
            int d = cand - a;
            cur_row[a] = (int16_t)d;
            if (a <= B) small_D[b][a] = (int16_t)d;
            used[cand] = stamp;
            while (used[min_free] == stamp) ++min_free;
            int idx = d + 128;
            col_mask[a][idx >> 6] |= (1ULL << (idx & 63));
        }

        if (b >= 50 || b == 9 || b == 27 || b == 35 || b == 37 || b == 41) {
            int start = 20000000;
            if (b >= 67) start = 24000000; // check on [start, A) -- wait: if period=3,686,400 and A=28,000,000, A-start must be >= 2*period!
            // With start=20,000,000, A - start = 8,000,000 > 2 * 3,686,400 = 7,372,800!
            // What if onset(69) or onset(70) > 20,000,000? Let's check start=20,500,000 -> A-start = 7,500,000 > 7,372,800!
            if (b >= 67) start = 20500000;
            int period = find_period_z(cur_row.data(), start, A);
            int onset = -1;
            if (period != -1) {
                onset = start;
                while (onset > 0 && cur_row[onset - 1] == cur_row[onset - 1 + period]) --onset;
            }
            int max_abs = 0;
            for (int a = start; a < A; ++a) {
                int ad = std::abs((int)cur_row[a]);
                if (ad > max_abs) max_abs = ad;
            }
            int p2 = 0, odd = period;
            if (period > 0) while (odd % 2 == 0) { odd /= 2; ++p2; }

            // Compute indicator counts over full period in n past onset (for k=10)
            size_t n_cols = 0, n_inds = 0;
            if (period > 0) {
                int n_period = period / std::gcd(period, step);
                int n_lo = (onset + step - 1) / step + 1;
                int n_hi = std::min(A / step, n_lo + n_period + 16);
                std::unordered_set<uint64_t> col_hashes, ind_hashes;
                for (int x = max_abs; x < step - max_abs; ++x) {
                    uint64_t ch1 = 14695981039346656037ULL, ch2 = 0x9e3779b97f4a7c15ULL;
                    for (int n = n_lo; n < n_hi; ++n) {
                        uint64_t v = (uint64_t)(cur_row[n * step + x] + 100);
                        ch1 ^= v; ch1 *= 1099511628211ULL;
                        ch2 = (ch2 * 1315423911ULL) ^ (v + 0x517cc1b727220a95ULL);
                    }
                    col_hashes.insert(ch1 ^ (ch2 << 1));
                    for (int d = -max_abs; d <= max_abs; ++d) {
                        uint64_t h1 = 14695981039346656037ULL, h2 = 0x9e3779b97f4a7c15ULL;
                        bool any = false;
                        for (int n = n_lo; n < n_hi; ++n) {
                            uint64_t bit = (cur_row[n * step + x] == d) ? 1ULL : 0ULL;
                            if (bit) any = true;
                            h1 ^= bit; h1 *= 1099511628211ULL;
                            h2 = (h2 * 1315423911ULL) ^ (bit + 0x517cc1b727220a95ULL);
                        }
                        if (any) ind_hashes.insert(h1 ^ (h2 << 1));
                    }
                }
                n_cols = col_hashes.size();
                n_inds = ind_hashes.size();
            }

            std::cout << "b=" << std::setw(2) << b
                      << " | max|D|=" << std::setw(2) << max_abs
                      << " | onset=" << std::setw(8) << onset
                      << " | period=" << std::setw(7) << period
                      << " (2^" << std::setw(2) << p2 << "*" << std::setw(3) << odd << ")"
                      << " | cols=" << std::setw(4) << n_cols
                      << " | inds=" << std::setw(5) << n_inds << "\n";
            std::cout.flush();
        }
    }
    return 0;
}
