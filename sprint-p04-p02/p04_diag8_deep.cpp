#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <vector>

// Fast computation of rows b = 0..B of P04 F(b, a) for a = 0..A-1.
// Since {(a, b, c) : F(a, b) = c} is totally symmetric,
// for a >= B and d >= 1: F(a, a+d) = c (with c <= B) iff F(c, a) = a + d.
// If for some a >= B, no c <= B has F(c, a) = a + d, then F(a, a+d) > B.

int main(int argc, char** argv) {
    const int B = (argc >= 2) ? std::stoi(argv[1]) : 128;
    const int W = (argc >= 3) ? std::stoi(argv[2]) : 22; // A = 4,194,304
    const int A = 1 << W;
    std::cout << "Computing rows b=0.." << B << " up to A=" << A << "...\n";

    // Store F(b, a) - a for b <= B? Actually we only need F(b, a) for a <= B (symmetry)
    // and F(b, a) - a for checking F(a, a+d) = b!
    // Use col_bits for a in [0, A): offset = F(j, a) - a + 256 in [0, 512) -> 8 u64 words per a.
    // Fallback vector if offset outside [0, 512).
    const int OFF_BIAS = 256;
    const int COL_WORDS = 8; // covers [-256, 255]
    std::vector<uint64_t> col_bits((size_t)A * COL_WORDS, 0);
    // For a <= B we also need F(a, b) for b > a, which equals F(a, b) computed at row a!
    // Store small triangular table for a, b <= B:
    std::vector<int> small_F((size_t)(B + 1) * (B + 1), -1);

    // Track F(a, a+8) for a in [0, A) (initialized to -1 meaning > B)
    std::vector<int> diag8(A, -1);
    std::vector<int> diag12(A, -1);
    std::vector<int> diag16(A, -1);

    std::vector<uint32_t> used(A + 4 * B + 1024, 0);
    uint32_t stamp = 1;

    int min_off = 0, max_off = 0;

    for (int b = 0; b <= B; ++b) {
        ++stamp;
        int min_free = 0;
        for (int a = 0; a < b; ++a) {
            int val = small_F[(size_t)a * (B + 1) + b];
            small_F[(size_t)b * (B + 1) + a] = val;
            used[val] = stamp;
            while (used[min_free] == stamp) ++min_free;
            if (b - a == 8) diag8[a] = val;
            if (b - a == 12) diag12[a] = val;
            if (b - a == 16) diag16[a] = val;
        }
        for (int a = b; a < A; ++a) {
            int cand;
            if (a == 0 && b == 0) {
                cand = 0;
            } else {
                cand = min_free;
                const uint64_t* cb = &col_bits[(size_t)a * COL_WORDS];
                while (true) {
                    if (used[cand] == stamp || cand == (a ^ b)) { ++cand; continue; }
                    int off = cand - a + OFF_BIAS;
                    assert(off >= 0 && off < 64 * COL_WORDS);
                    if ((cb[off >> 6] >> (off & 63)) & 1ULL) { ++cand; continue; }
                    break;
                }
            }
            if (a <= B) small_F[(size_t)b * (B + 1) + a] = cand;
            used[cand] = stamp;
            while (used[min_free] == stamp) ++min_free;

            int diff = cand - a;
            if (diff < min_off) min_off = diff;
            if (diff > max_off) max_off = diff;
            int off = diff + OFF_BIAS;
            assert(off >= 0 && off < 64 * COL_WORDS);
            col_bits[(size_t)a * COL_WORDS + (off >> 6)] |= (1ULL << (off & 63));

            if (diff == 8 && diag8[a] == -1) diag8[a] = b;
            if (diff == 12 && diag12[a] == -1) diag12[a] = b;
            if (diff == 16 && diag16[a] == -1) diag16[a] = b;
        }
    }

    std::cout << "Done! Observed F(b,a)-a range for b<=" << B << ": [" << min_off << ", " << max_off << "]\n\n";

    // Check diag8 on a == 62 mod 320
    std::cout << "=== F(a, a+8) on a = 320*t + 62 ===\n";
    int max_seen = 0, unres = 0;
    std::vector<int> spike_vals;
    for (int t = 0; 320 * t + 62 < A; ++t) {
        int a = 320 * t + 62;
        int v = diag8[a];
        spike_vals.push_back(v);
        if (v == -1) ++unres;
        if (v > max_seen) {
            max_seen = v;
            std::cout << "  NEW RECORD t=" << std::setw(5) << t << " a=" << std::setw(7) << a
                      << " F(a,a+8)=" << v << "\n";
        }
    }
    std::cout << "Total t with 320t+62 < A: " << spike_vals.size()
              << ", unresolved (> " << B << "): " << unres << "\n";

    // Check first 80 values of spike_vals
    std::cout << "First 80 values of F(320t+62, 320t+70):\n";
    for (int t = 0; t < 80 && t < (int)spike_vals.size(); ++t) {
        std::cout << std::setw(3) << spike_vals[t] << ((t % 12 == 11) ? "\n" : " ");
    }
    std::cout << "\n";

    // Check period of diag8 on [A/2, A) excluding a == 62 mod 320!
    int non62_diffs = 0;
    for (int a = A / 2; a + 320 < A; ++a) {
        if (a % 320 == 62) continue;
        if (diag8[a] != diag8[a + 320]) {
            if (non62_diffs < 20) {
                std::cout << "  non-62 diff at a=" << a << " (mod 320=" << (a % 320) << "): "
                          << diag8[a] << " vs " << diag8[a + 320] << "\n";
            }
            ++non62_diffs;
        }
    }
    std::cout << "Non-(62 mod 320) period-320 diffs in [" << A / 2 << ", " << A << "): " << non62_diffs << "\n";

    // Check if ANY other residue class mod 320 has spikes or non-periodicity, and check diag12, diag16!
    int d12_unres = 0, d16_unres = 0;
    for (int a = 4096; a < A; ++a) {
        if (diag12[a] == -1) ++d12_unres;
        if (diag16[a] == -1) ++d16_unres;
    }
    std::cout << "Unresolved (> " << B << ") for a>=4096: diag12=" << d12_unres << ", diag16=" << d16_unres << "\n";
    return 0;
}
