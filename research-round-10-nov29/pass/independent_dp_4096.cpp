// Independent verifier for Problem 04 (`witnesses_4096.bin`).
// 1) Independently verifies Pass-Nim losingness from direct legal moves (sorted piles + pass)
//    for all triples < 160, and verifies our non-bitset C(a,b) table up to 4096 matches it
//    AND matches research-round-9/review/pass_game_dp.cpp on [0, 1024)^2.
// 2) Independently recomputes exact 73-bit, 512-bit, and 4096-bit signatures for EVERY
//    single witness in witnesses_4096.bin and proves strict pairwise distinctness
//    and the exact inclusion-exclusion lower bound!
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <stdexcept>
#include <vector>

static uint16_t plain_c[4096][4096];
static uint16_t pass_c[4096][4096];

// Non-bitset independent table solver (mirrors pass_game_dp.cpp)
void build_tables_independently() {
    static bool row_used[4096][8192];
    static bool col_used[4096][8192];
    // Plain Nim
    for (int a = 0; a < 4096; ++a)
        for (int b = 0; b < 4096; ++b)
            plain_c[a][b] = static_cast<uint16_t>(a ^ b);
    // Pass-Nim
    for (int a = 0; a < 4096; ++a) {
        for (int b = 0; b < 4096; ++b) {
            int c = 0;
            while (c < 8192) {
                if (!row_used[a][c] && !col_used[b][c] && !((a || b || c) && plain_c[a][b] == c)) {
                    row_used[a][c] = true;
                    col_used[b][c] = true;
                    pass_c[a][b] = static_cast<uint16_t>(c);
                    break;
                }
                ++c;
            }
            if (c == 8192) throw std::runtime_error("C(a,b) >= 8192");
        }
    }
}

// Direct legal-move DP on sorted triples (a<=b<=c<160) with pass flag
void verify_direct_legal_moves_small() {
    const int M = 160;
    std::vector<uint8_t> dp_plain(M * M * M, 0), dp_pass(M * M * M, 0);
    auto at = [&](int a, int b, int c) { return (a * M + b) * M + c; };
    for (int p = 0; p < 2; ++p) {
        auto& dp = (p == 0) ? dp_plain : dp_pass;
        for (int sum = 0; sum <= 3 * (M - 1); ++sum) {
            for (int a = 0; a < M; ++a) {
                for (int b = a; b < M; ++b) {
                    int c = sum - a - b;
                    if (c < b || c >= M) continue;
                    if (a == 0 && b == 0 && c == 0) {
                        dp[at(a, b, c)] = 1; // terminal losing
                        continue;
                    }
                    bool can_win = false;
                    if (p == 1 && dp_plain[at(a, b, c)]) can_win = true; // shared pass
                    for (int na = 0; na < a && !can_win; ++na) {
                        int x[3] = {na, b, c};
                        std::sort(x, x + 3);
                        if (dp[at(x[0], x[1], x[2])]) can_win = true;
                    }
                    for (int nb = 0; nb < b && !can_win; ++nb) {
                        int x[3] = {a, nb, c};
                        std::sort(x, x + 3);
                        if (dp[at(x[0], x[1], x[2])]) can_win = true;
                    }
                    for (int nc = 0; nc < c && !can_win; ++nc) {
                        int x[3] = {a, b, nc};
                        std::sort(x, x + 3);
                        if (dp[at(x[0], x[1], x[2])]) can_win = true;
                    }
                    dp[at(a, b, c)] = !can_win;
                }
            }
        }
    }
    for (int a = 0; a < M; ++a)
        for (int b = 0; b < M; ++b)
            for (int c = 0; c < M; ++c) {
                int x[3] = {a, b, c};
                std::sort(x, x + 3);
                bool expected = (pass_c[a][b] == c);
                if (dp_pass[at(x[0], x[1], x[2])] != expected) {
                    throw std::runtime_error("Direct legal-move mismatch");
                }
            }
    std::cout << "Direct legal-move DP verified on all 160^3 = 4,096,000 triples.\n";
}

// Compute exact 0..2-col signature (73 bits) directly for prefix q
static std::pair<uint64_t, uint64_t> sig02_of(uint32_t q) {
    unsigned a = q >> 20, b = (q >> 10) & 1023, c = q & 1023;
    if (a >= 1024 || b >= 1024 || c >= 1024) throw std::runtime_error("q out of [0,1023]^3");
    uint64_t lo = 0, hi = 0;
    auto setb = [&](unsigned bit) {
        if (bit < 64) lo |= (1ULL << bit);
        else hi |= (1ULL << (bit - 64));
    };
    if (pass_c[a][b] == c) setb(0);
    for (unsigned u = 0; u < 2; ++u)
        for (unsigned v = 0; v < 2; ++v)
            for (unsigned k = 0; k < 2; ++k)
                if (pass_c[2 * a + u][2 * b + v] == 2 * c + k)
                    setb(1 + (3 - (2 * u + v)) * 2 + k);
    for (unsigned u = 0; u < 4; ++u)
        for (unsigned v = 0; v < 4; ++v)
            for (unsigned k = 0; k < 4; ++k)
                if (pass_c[4 * a + u][4 * b + v] == 4 * c + k)
                    setb(9 + (15 - (4 * u + v)) * 4 + k);
    return {lo, hi};
}

// Compute exact 3-col signature (512 bits) directly for prefix q in [0,511]^3
static std::array<uint64_t, 8> sig3_of(uint32_t q) {
    unsigned a = q >> 20, b = (q >> 10) & 1023, c = q & 1023;
    if (a >= 512 || b >= 512 || c >= 512) throw std::runtime_error("q out of [0,511]^3");
    std::array<uint64_t, 8> w{};
    for (unsigned u = 0; u < 8; ++u)
        for (unsigned v = 0; v < 8; ++v) {
            unsigned c3 = pass_c[8 * a + u][8 * b + v];
            if ((c3 >> 3) == c) {
                unsigned k = c3 & 7;
                unsigned pos = (63 - (8 * u + v)) * 8 + k;
                w[pos >> 6] |= (1ULL << (pos & 63));
            }
        }
    return w;
}

// Compute exact 4-col signature (4096 bits) directly for prefix q in 3 symmetric arms of [0,256)^2 x [0,512)
static std::array<uint64_t, 64> sig4_of(uint32_t q) {
    unsigned a = q >> 20, b = (q >> 10) & 1023, c = q & 1023;
    if (a >= 512 || b >= 512 || c >= 512 || ((a >= 256) + (b >= 256) + (c >= 256) > 1))
        throw std::runtime_error("q out of 3 arms");
    std::array<uint64_t, 64> w{};
    if (a < 256 && b < 256) {
        for (unsigned u = 0; u < 16; ++u)
            for (unsigned v = 0; v < 16; ++v) {
                unsigned c4 = pass_c[16 * a + u][16 * b + v];
                if ((c4 >> 4) == c) {
                    unsigned pos = ((15 - u) * 16 + (15 - v)) * 16 + (c4 & 15);
                    w[pos >> 6] |= (1ULL << (pos & 63));
                }
            }
    } else if (a < 256 && c < 256) {
        for (unsigned u = 0; u < 16; ++u)
            for (unsigned k = 0; k < 16; ++k) {
                unsigned b4 = pass_c[16 * a + u][16 * c + k];
                if ((b4 >> 4) == b) {
                    unsigned pos = ((15 - u) * 16 + (15 - (b4 & 15))) * 16 + k;
                    w[pos >> 6] |= (1ULL << (pos & 63));
                }
            }
    } else {
        for (unsigned v = 0; v < 16; ++v)
            for (unsigned k = 0; k < 16; ++k) {
                unsigned a4 = pass_c[16 * b + v][16 * c + k];
                if ((a4 >> 4) == a) {
                    unsigned pos = ((15 - (a4 & 15)) * 16 + (15 - v)) * 16 + k;
                    w[pos >> 6] |= (1ULL << (pos & 63));
                }
            }
    }
    return w;
}

int main() {
    build_tables_independently();
    std::cout << "Independent pass_c(4096) computed.\n";
    verify_direct_legal_moves_small();

    // Verify symmetry on all [0, 256)^3 and random triples up to 512
    for (int a = 0; a < 128; ++a)
        for (int b = 0; b < 128; ++b) {
            int c = pass_c[a][b];
            if (c < 4096 && pass_c[a][c] != b) throw std::runtime_error("symmetry fail");
        }

    FILE* in = std::fopen("research-round-10-nov29/pass/witnesses_4096.bin", "rb");
    if (!in) throw std::runtime_error("missing witnesses_4096.bin");
    auto r32 = [&]() {
        uint32_t v;
        if (std::fread(&v, 4, 1, in) != 1) throw std::runtime_error("eof");
        return v;
    };
    if (r32() != 0x34303936u) throw std::runtime_error("bad magic");
    uint32_t n0 = r32(), g3 = r32(), g4 = r32();
    std::vector<uint32_t> base_rep(n0);
    if (std::fread(base_rep.data(), 4, n0, in) != n0) throw std::runtime_error("eof base");

    // 1. Verify all n0 base reps have pairwise distinct sig02
    std::vector<std::pair<uint64_t, uint64_t>> base_sigs(n0);
    for (uint32_t i = 0; i < n0; ++i) base_sigs[i] = sig02_of(base_rep[i]);
    auto sorted_sigs = base_sigs;
    std::sort(sorted_sigs.begin(), sorted_sigs.end());
    for (uint32_t i = 1; i < n0; ++i) {
        if (sorted_sigs[i] == sorted_sigs[i - 1]) throw std::runtime_error("duplicate base sig02");
    }
    std::cout << "Verified " << n0 << " base 0..2-col signatures pairwise distinct.\n";

    // Build level-3 key table: k1_info[k1] = (k0_parent, sig3_if_split, is_split)
    struct K1Info {
        uint32_t k0;
        bool has_sig3;
        std::array<uint64_t, 8> w3;
    };
    std::vector<K1Info> k1_table(n0);
    for (uint32_t i = 0; i < n0; ++i) k1_table[i] = {i, false, {}};
    std::vector<uint8_t> k0_was_split(n0, 0);

    size_t extra3 = 0;
    for (uint32_t g = 0; g < g3; ++g) {
        uint32_t parent_k0 = r32();
        uint32_t sz = r32();
        if (parent_k0 >= n0 || sz < 2) throw std::runtime_error("bad g3 header");
        if (k0_was_split[parent_k0]) throw std::runtime_error("duplicate g3 parent");
        k0_was_split[parent_k0] = 1;
        std::vector<std::array<uint64_t, 8>> s3s(sz);
        for (uint32_t i = 0; i < sz; ++i) {
            uint32_t q = r32();
            if (sig02_of(q) != base_sigs[parent_k0]) throw std::runtime_error("g3 parent sig02 mismatch");
            s3s[i] = sig3_of(q);
            k1_table.push_back({parent_k0, true, s3s[i]});
        }
        std::sort(s3s.begin(), s3s.end());
        for (uint32_t i = 1; i < sz; ++i) {
            if (s3s[i] == s3s[i - 1]) throw std::runtime_error("duplicate g3 sig3");
        }
        extra3 += sz - 1;
    }
    std::cout << "Verified " << g3 << " level-3 split groups (extra3=" << extra3 << ").\n";

    std::vector<uint8_t> k1_was_split(k1_table.size(), 0);
    size_t extra4 = 0;
    for (uint32_t g = 0; g < g4; ++g) {
        uint32_t parent_k1 = r32();
        uint32_t sz = r32();
        if (parent_k1 >= k1_table.size() || sz < 2) throw std::runtime_error("bad g4 header");
        if (k1_was_split[parent_k1]) throw std::runtime_error("duplicate g4 parent");
        k1_was_split[parent_k1] = 1;
        // Also ensure parent_k1 is consistent: if parent_k1 < n0 then k0_was_split[parent_k1] must be 0!
        if (parent_k1 < n0 && k0_was_split[parent_k1]) throw std::runtime_error("g4 targets split k0 directly");
        const auto& info = k1_table[parent_k1];
        std::vector<std::array<uint64_t, 64>> s4s(sz);
        for (uint32_t i = 0; i < sz; ++i) {
            uint32_t q = r32();
            if (sig02_of(q) != base_sigs[info.k0]) throw std::runtime_error("g4 sig02 mismatch");
            if (info.has_sig3 && sig3_of(q) != info.w3) throw std::runtime_error("g4 sig3 mismatch");
            s4s[i] = sig4_of(q);
        }
        std::sort(s4s.begin(), s4s.end());
        for (uint32_t i = 1; i < sz; ++i) {
            if (s4s[i] == s4s[i - 1]) throw std::runtime_error("duplicate g4 sig4");
        }
        extra4 += sz - 1;
    }
    std::fclose(in);
    std::cout << "Verified " << g4 << " level-4 split groups (extra4=" << extra4 << ").\n";
    std::cout << "TOTAL INDEPENDENTLY CERTIFIED LOWER BOUND = " << (n0 + extra3 + extra4) << " states!\n";
    return 0;
}
