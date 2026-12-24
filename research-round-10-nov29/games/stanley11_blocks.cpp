// Problem 11: Exact Round-3 a_k-anchored M-block endpoint certificate check up to k=65,536.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

using Int = std::int64_t;
struct Ratio {
    Int n, d;
    bool operator<(const Ratio& r) const { return (__int128)n * r.d < (__int128)r.n * d; }
    bool operator>(const Ratio& r) const { return (__int128)n * r.d > (__int128)r.n * d; }
    double val() const { return static_cast<double>(n) / static_cast<double>(d); }
};

int main() {
    const int KMAX = 131072;
    std::vector<int> a;
    a.reserve(KMAX + 1);
    a.push_back(0);
    a.push_back(4);

    const uint64_t CAP = 550000000ULL;
    std::vector<uint64_t> forb((CAP >> 6) + 1, 0ULL);
    forb[8 >> 6] |= (1ULL << (8 & 63));
    uint64_t cand = 5;
    while (static_cast<int>(a.size()) <= KMAX) {
        while ((forb[cand >> 6] >> (cand & 63)) & 1ULL) ++cand;
        int cur = static_cast<int>(cand);
        for (int aj : a) {
            uint64_t f = 2ULL * cur - aj;
            if (f < CAP) forb[f >> 6] |= (1ULL << (f & 63));
        }
        a.push_back(cur);
        ++cand;
    }

    auto exact_pairs = [&](int k) {
        int i = 0; Int cnt = 0;
        for (int j = 0; j < k; ++j) {
            while (2LL * a[j] - a[i] >= a[k]) ++i;
            cnt += j - i;
        }
        return cnt;
    };

    auto block_bounds = [&](int k, int M) -> std::pair<Int, Int> {
        int B = k / M;
        Int lo = 0, hi = 0;
        Int ak = a[k];
        std::vector<std::pair<int,int>> rng(M);
        for (int r = 0; r < M; ++r) rng[r] = {a[r * B], a[(r + 1) * B - 1]};
        for (int j = 0; j < M; ++j) {
            for (int i = 0; i <= j; ++i) {
                Int cnt = (i < j) ? static_cast<Int>(B) * B : static_cast<Int>(B) * (B - 1) / 2;
                if (2LL * rng[j].second - rng[i].first < ak) lo += cnt;
                if (2LL * rng[j].first - rng[i].second < ak) hi += cnt;
            }
        }
        return {lo, hi};
    };

    // Note: Round 3 anchored to k/M blocks in [0, k) and SAME block count M (or 2M blocks in [0, 2k))!
    // Wait: in stanley_blocks.py lines 30-34:
    //   b = k // h; _, old = bounds(terms, k, b); new, _ = bounds(terms, 2*k, b)
    // That uses `h` blocks for `k` AND `2h` blocks for `2k` (same block size `b = k/h`)!
    std::cout << "k | exact_inc | min_M_for_k (block_size=k/M) | M=64_bound | M=128_bound | M=256_bound\n";
    for (int k = 16; k <= 65536; k *= 2) {
        Int pk = exact_pairs(k), p2k = exact_pairs(2 * k);
        Int hk = a[k] - k - 3, h2k = a[2 * k] - 2 * k - 3;
        double exact_inc = static_cast<double>(p2k) / h2k - static_cast<double>(pk) / hk;
        int min_M = -1;
        for (int M = 1; M <= k; M *= 2) {
            auto [_, old_ub] = block_bounds(k, M);
            auto [new_lb, __] = block_bounds(2 * k, 2 * M);
            if (__int128(new_lb) * hk > __int128(old_ub) * h2k) {
                min_M = M;
                break;
            }
        }
        auto val_for = [&](int M) -> double {
            if (M > k) return -999.0;
            auto [_, old_ub] = block_bounds(k, M);
            auto [new_lb, __] = block_bounds(2 * k, 2 * M);
            return static_cast<double>(new_lb) / h2k - static_cast<double>(old_ub) / hk;
        };
        std::cout << k << " | " << exact_inc << " | min_M=" << min_M
                  << " | M64=" << val_for(64) << " | M128=" << val_for(128)
                  << " | M256=" << val_for(256) << "\n";
    }
    return 0;
}
