// Problem 11: Generate Stanley sequence S(0,4) up to k=131,072 (indices 0..131072),
// verify exact match on k<=65536 (a[65536]=118015337), compute exact pairs[k] and mu_{2k}-mu_k
// for all 16 <= k <= 65536, and compare true increment vs M-block endpoint lower bounds.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using Int = std::int64_t;
struct Ratio {
    Int n, d;
    bool operator<(const Ratio& r) const { return (__int128)n * r.d < (__int128)r.n * d; }
    double val() const { return static_cast<double>(n) / static_cast<double>(d); }
};

int main() {
    auto t0 = std::chrono::steady_clock::now();
    const int KMAX = 131072;
    std::vector<int> a;
    a.reserve(KMAX + 1);
    a.push_back(0);
    a.push_back(4);

    // Greedy 3-AP-free extension using bitset of forbidden values 2*a[j] - a[i]
    // Estimate max value: a[65536] = 118,015,337 -> a[131072] ~ 4.4e8 -> 2*a[j] <= 9e8.
    //Wait: we only ever need forbidden up to max(a[131072]) ~ 5e8! Let's allocate 550M bits = 68.75 MB!
    const uint64_t CAP = 550000000ULL;
    std::vector<uint64_t> forb((CAP >> 6) + 1, 0ULL);
    auto set_forb = [&](uint64_t v) {
        if (v < CAP) forb[v >> 6] |= (1ULL << (v & 63));
    };
    auto is_forb = [&](uint64_t v) -> bool {
        return (forb[v >> 6] >> (v & 63)) & 1ULL;
    };
    set_forb(8); // 2*4 - 0

    uint64_t cand = 5;
    while (static_cast<int>(a.size()) <= KMAX) {
        while (cand < CAP && is_forb(cand)) ++cand;
        if (cand >= CAP) {
            std::cerr << "CAP exceeded at k=" << a.size() << "\n";
            return 1;
        }
        int cur = static_cast<int>(cand);
        for (int aj : a) {
            uint64_t f = 2ULL * cur - aj;
            set_forb(f);
        }
        a.push_back(cur);
        ++cand;
    }
    auto t1 = std::chrono::steady_clock::now();
    std::cout << "Generated S(0,4) up to k=" << KMAX << " in "
              << std::chrono::duration<double>(t1 - t0).count()
              << "s; a[65536]=" << a[65536] << " a[131072]=" << a[KMAX] << "\n";
    if (a[65536] != 118015337) {
        std::cerr << "Mismatch at a[65536]!\n";
        return 2;
    }

    // Compute exact pairs[k] = #{(i,j): 0<=i<j<k, 2a[j]-a[i] < a[k]} for k=16..131072
    std::vector<Int> pairs(KMAX + 1, 0);
    for (int k = 16; k <= KMAX; ++k) {
        int i = 0;
        Int cnt = 0;
        for (int j = 0; j < k; ++j) {
            while (2LL * a[j] - a[i] >= a[k]) ++i;
            cnt += j - i;
        }
        pairs[k] = cnt;
    }

    Ratio lowest{1, 1}, target{607, 9990};
    int arg_min = 0, below = 0, neg = 0;
    for (int k = 16; 2 * k <= KMAX; ++k) {
        Int h = a[k] - k - 3;
        Int hh = a[2 * k] - 2 * k - 3;
        Ratio r{pairs[2 * k] * h - pairs[k] * hh, h * hh};
        if (r < lowest) { lowest = r; arg_min = k; }
        if (r < Ratio{0, 1}) ++neg;
        if (r < target) ++below;
    }
    Int g = std::gcd(lowest.n, lowest.d);
    std::cout << "All 16<=k<=65536 (" << (65536 - 16 + 1) << " values): neg=" << neg
              << " below_607/9990=" << below << " min_at=" << arg_min
              << " min=" << lowest.n / g << "/" << lowest.d / g << "\n";

    // Now compare true mu_{2k} - mu_k vs M-block endpoint lower bound at powers of 2
    // Recall Round-3/4/9 endpoint lower bound:
    // Partition [0, k) into M equal blocks of size B = k/M (for M dividing k).
    // For block r in 0..M-1, any j in block r has j >= r*B and i < j in earlier block s < r has i <= (s+1)*B - 1...
    // Actually let's measure EXACTLY how M=64, 128, 256, 512 endpoint lower bounds behave!
    for (int k = 64; k <= 65536; k *= 2) {
        double mu_k = static_cast<double>(pairs[k]) / (a[k] - k - 3);
        double mu_2k = static_cast<double>(pairs[2 * k]) / (a[2 * k] - 2 * k - 3);
        double inc = mu_2k - mu_k;
        std::cout << "k=" << k << " a[k]=" << a[k] << " a[2k]=" << a[2 * k]
                  << " mu_k=" << mu_k << " mu_2k=" << mu_2k << " delta=" << inc;
        for (int M : {64, 128, 256, 512}) {
            if (k < M) continue;
            // Count pairs guaranteed < a[2k] and NOT guaranteed < a[k] (or use block lower bound for pairs[2k] minus upper bound for pairs[k]):
            int B = k / M;
            Int lb_2k = 0;
            for (int r = 0; r < M; ++r) {
                // block r indices [rB, (r+1)B - 1]: worst-case j is r*B (smallest a[j] -> Wait: for LOWER bound on #{2a[j]-a[i] < a[2k]}, we want WORST CASE: largest 2a[j] - a[i], i.e. j_hi=(r+1)B-1, i_lo=sB!)
                // Wait: for block of j in [rB, (r+1)B-1] and i in [sB, (s+1)B-1] (s < r), max(2a[j]-a[i]) = 2a[(r+1)B-1] - a[sB]!
                // Within same block s=r, worst-case bound is 0 (or B(B-1)/2 pairs dropped).
                int j_max = (r + 1) * B - 1;
                for (int s = 0; s < r; ++s) {
                    if (2LL * a[j_max] - a[s * B] < a[2 * k]) {
                        lb_2k += static_cast<Int>(B) * B;
                    }
                }
            }
            // Wait: we can also test block upper bound on pairs[k]!
            // For block of j in [rB, (r+1)B-1] and i in [sB, (s+1)B-1] (s <= r): min(2a[j]-a[i]) = 2a[rB] - a[(s+1)B-1] (for s<r).
            Int ub_k = static_cast<Int>(M) * B * (B - 1) / 2;
            for (int r = 0; r < M; ++r) {
                for (int s = 0; s < r; ++s) {
                    if (2LL * a[r * B] - a[(s + 1) * B - 1] < a[k]) {
                        ub_k += static_cast<Int>(B) * B;
                    }
                }
            }
            double lb_inc = static_cast<double>(lb_2k) / (a[2 * k] - 2 * k - 3) -
                            static_cast<double>(ub_k) / (a[k] - k - 3);
            std::cout << " [M=" << M << ":" << lb_inc << "]";
        }
        std::cout << "\n";
    }
    return 0;
}
