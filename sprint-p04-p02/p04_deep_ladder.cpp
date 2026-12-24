#include <algorithm>
#include <array>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using u128 = __uint128_t;

static inline int ctz128(u128 x) {
    uint64_t lo = (uint64_t)x;
    if (lo != 0) return __builtin_ctzll(lo);
    return 64 + __builtin_ctzll((uint64_t)(x >> 64));
}

std::string factor_str(int64_t n) {
    if (n <= 0) return "?";
    if (n == 1) return "1";
    std::string s;
    bool first = true;
    for (int64_t p = 2; p * p <= n; ++p) {
        if (n % p == 0) {
            int e = 0;
            while (n % p == 0) { n /= p; ++e; }
            if (!first) s += "*";
            first = false;
            s += std::to_string(p);
            if (e > 1) s += "^" + std::to_string(e);
        }
    }
    if (n > 1) {
        if (!first) s += "*";
        s += std::to_string(n);
    }
    return s;
}

int main() {
    const int B0 = 59;
    const int64_t P59 = 1843200; // period(59), lcm of periods 0..59 and 64
    const int64_t a_init = 7200000; // > onset(59) = 7,146,992
    const int A_pre = a_init + (int)P59 + 100; // 9,043,300
    std::cout << "Precomputing rows 0.." << B0 << " up to A_pre=" << A_pre << "...\n";

    std::vector<std::vector<int16_t>> small_D(128, std::vector<int16_t>(128, 0));
    std::vector<u128> col_mask(A_pre, 0);
    std::vector<uint32_t> used(A_pre + 512, 0);
    uint32_t stamp = 1;

    for (int b = 0; b <= B0; ++b) {
        ++stamp;
        int min_free = 0;
        for (int a = 0; a < b; ++a) {
            int val = b + (int)small_D[a][b];
            int d = val - a;
            small_D[b][a] = (int16_t)d;
            used[val] = stamp;
            while (used[min_free] == stamp) ++min_free;
            if (d >= -64 && d < 64) col_mask[a] |= ((u128)1 << (d + 64));
        }
        for (int a = b; a < A_pre; ++a) {
            if (a == 0 && b == 0) {
                small_D[0][0] = 0; used[0] = stamp; min_free = 1;
                col_mask[0] |= ((u128)1 << 64);
                continue;
            }
            int cand = min_free;
            u128 cm = col_mask[a];
            int forbid = a ^ b;
            while (true) {
                if (used[cand] == stamp || cand == forbid) { ++cand; continue; }
                int d = cand - a;
                if (d >= -64 && d < 64 && ((cm >> (d + 64)) & 1)) { ++cand; continue; }
                break;
            }
            int d = cand - a;
            if (a < 128) small_D[b][a] = (int16_t)d;
            used[cand] = stamp;
            while (used[min_free] == stamp) ++min_free;
            if (d >= -64 && d < 64) col_mask[a] |= ((u128)1 << (d + 64));
        }
    }

    for (int64_t a = a_init; a < a_init + 100; ++a) {
        if (col_mask[a] != col_mask[a + P59]) {
            std::cerr << "ERROR: col_mask[0..59] not periodic at a=" << a << "\n";
            return 1;
        }
    }

    int64_t a_sync = a_init;
    int64_t P_cur = P59;
    std::vector<u128> p_col(P_cur);
    for (int64_t r = 0; r < P_cur; ++r) p_col[r] = col_mask[a_sync + r];
    col_mask.resize(a_sync);

    for (int b = 60; b <= 80; ++b) {
        // Ensure P_cur is a multiple of 2^{bits(b)}
        int pow2_b = 1;
        while (pow2_b <= b) pow2_b <<= 1;
        if (P_cur % pow2_b != 0) {
            int64_t mult = pow2_b / std::gcd(P_cur, (int64_t)pow2_b);
            std::vector<u128> np(P_cur * mult);
            for (int64_t k = 0; k < mult; ++k)
                for (int64_t t = 0; t < P_cur; ++t)
                    np[k * P_cur + t] = p_col[t];
            p_col.swap(np);
            P_cur *= mult;
        }

        // Compute prefix 0..a_sync-1
        if ((int64_t)used.size() < a_sync + 512) used.assign(a_sync + 512, 0);
        ++stamp;
        if (stamp == 0) { std::fill(used.begin(), used.end(), 0); stamp = 1; }
        int min_free = 0;
        for (int a = 0; a < b; ++a) {
            int val = b + (int)small_D[a][b];
            int d = val - a;
            small_D[b][a] = (int16_t)d;
            used[val] = stamp;
            while (used[min_free] == stamp) ++min_free;
            if (d >= -64 && d < 64) col_mask[a] |= ((u128)1 << (d + 64));
        }
        for (int64_t a = b; a < a_sync; ++a) {
            int cand = min_free;
            u128 cm = col_mask[a];
            int64_t forbid = a ^ b;
            while (true) {
                if (used[cand] == stamp || cand == forbid) { ++cand; continue; }
                int d = (int)(cand - a);
                if (d >= -64 && d < 64 && ((cm >> (d + 64)) & 1)) { ++cand; continue; }
                break;
            }
            int d = (int)(cand - a);
            if (a < 128) small_D[b][a] = (int16_t)d;
            used[cand] = stamp;
            while (used[min_free] == stamp) ++min_free;
            if (d >= -64 && d < 64) col_mask[a] |= ((u128)1 << (d + 64));
        }

        u128 G0 = 0;
        for (int i = 0; i < 128; ++i) {
            int64_t v = a_sync + i - 64;
            if (used[v] != stamp) G0 |= ((u128)1 << i);
        }

        auto step_period = [&](u128 G) -> u128 {
            for (int64_t t = 0; t < P_cur; ++t) {
                int64_t a = a_sync + t;
                int64_t x = (a ^ b) - a;
                u128 forb = p_col[t];
                if (x >= -64 && x < 64) forb |= ((u128)1 << (x + 64));
                u128 avail = G & ~forb;
                int pos = ctz128(avail);
                G &= ~((u128)1 << pos);
                if (G & 1) {
                    std::cerr << "Maya underflow at b=" << b << " t=" << t << "\n";
                    exit(1);
                }
                G >>= 1;
                G |= ((u128)1 << 127);
            }
            return G;
        };

        int64_t power = 1, lam = 1;
        u128 tort = G0;
        u128 hare = step_period(G0);
        const int64_t MAX_K = 400;
        int64_t steps_done = 1;
        while (tort != hare && steps_done < MAX_K) {
            if (power == lam) {
                tort = hare;
                power *= 2;
                lam = 0;
            }
            hare = step_period(hare);
            ++lam;
            ++steps_done;
        }
        if (tort != hare) {
            std::cout << "b=" << b << " | NO CYCLE in " << MAX_K << " * " << P_cur << " = " << (MAX_K * P_cur) << " steps!\n";
            break;
        }
        tort = G0;
        hare = G0;
        for (int64_t i = 0; i < lam; ++i) hare = step_period(hare);
        int64_t mu = 0;
        while (tort != hare) {
            tort = step_period(tort);
            hare = step_period(hare);
            ++mu;
        }

        int64_t new_a_sync = a_sync + mu * P_cur;
        int64_t P_new = lam * P_cur;
        // Extend col_mask from a_sync to new_a_sync if mu > 0
        if (mu > 0) {
            col_mask.resize(new_a_sync);
            u128 G = G0;
            for (int64_t k = 0; k < mu; ++k) {
                for (int64_t t = 0; t < P_cur; ++t) {
                    int64_t a = a_sync + k * P_cur + t;
                    int64_t x = (a ^ b) - a;
                    u128 forb = p_col[t];
                    if (x >= -64 && x < 64) forb |= ((u128)1 << (x + 64));
                    u128 avail = G & ~forb;
                    int pos = ctz128(avail);
                    int d = pos - 64;
                    col_mask[a] = p_col[t] | ((u128)1 << pos);
                    G &= ~((u128)1 << pos);
                    G >>= 1;
                    G |= ((u128)1 << 127);
                }
            }
            G0 = G; // Now G0 is state at new_a_sync!
        }

        // Generate cyc[0..P_new-1] starting at new_a_sync
        std::vector<int8_t> cyc(P_new);
        int min_d = 100, max_d = -100;
        {
            u128 G = G0;
            for (int64_t k = 0; k < lam; ++k) {
                for (int64_t t = 0; t < P_cur; ++t) {
                    int64_t a = new_a_sync + k * P_cur + t;
                    int64_t x = (a ^ b) - a;
                    u128 forb = p_col[t];
                    if (x >= -64 && x < 64) forb |= ((u128)1 << (x + 64));
                    u128 avail = G & ~forb;
                    int pos = ctz128(avail);
                    int d = pos - 64;
                    cyc[k * P_cur + t] = (int8_t)d;
                    if (d < min_d) min_d = d;
                    if (d > max_d) max_d = d;
                    G &= ~((u128)1 << pos);
                    G >>= 1;
                    G |= ((u128)1 << 127);
                }
            }
        }

        int64_t min_p = P_new;
        for (int64_t d = 1; d < P_new; ++d) {
            if (P_new % d != 0) continue;
            bool ok = true;
            for (int64_t i = 0; i < P_new; ++i) {
                if (cyc[i] != cyc[(i + d) % P_new]) { ok = false; break; }
            }
            if (ok) { min_p = d; break; }
        }
        int p2 = 0; int64_t odd = min_p;
        while (odd % 2 == 0) { odd /= 2; ++p2; }
        std::cout << "b=" << std::setw(2) << b
                  << " | tail=[" << std::setw(3) << min_d << "," << std::setw(3) << max_d << "]"
                  << " | a_sync<=" << std::setw(9) << new_a_sync
                  << " | lam=" << std::setw(2) << lam
                  << " | period=" << std::setw(9) << min_p
                  << " = 2^" << std::setw(2) << p2 << " * " << std::setw(6) << odd
                  << " (" << factor_str(odd) << ")\n";
        std::cout.flush();

        if (P_new > 100000000LL || new_a_sync > 100000000LL) {
            std::cout << "Memory limit reached, stopping.\n";
            break;
        }
        std::vector<u128> next_p_col(P_new);
        for (int64_t k = 0; k < lam; ++k) {
            for (int64_t t = 0; t < P_cur; ++t) {
                int64_t idx = k * P_cur + t;
                next_p_col[idx] = p_col[t] | ((u128)1 << (cyc[idx] + 64));
            }
        }
        p_col.swap(next_p_col);
        P_cur = P_new;
        a_sync = new_a_sync;
    }
    return 0;
}
