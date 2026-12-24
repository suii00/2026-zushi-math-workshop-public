// Problem 04: Exact 4096-table Pass-Nim DFA state lower bound certifier (NO hashing assumptions).
// Outputs compact binary witness file `witnesses_4096.bin` containing all 1,833,381 exact witnesses.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <unordered_map>
#include <vector>

constexpr unsigned Side = 4096;
constexpr unsigned Third = 8192;
constexpr unsigned Words = Third / 64;

static uint64_t row_bits[Side][Words];
static uint64_t col_bits[Side][Words];
static uint16_t plain_tab[Side][Side];
static uint16_t pass_tab[Side][Side];

bool solve_table(bool can_pass, uint16_t out[Side][Side]) {
    std::fill(&row_bits[0][0], &row_bits[0][0] + Side * Words, 0ULL);
    std::fill(&col_bits[0][0], &col_bits[0][0] + Side * Words, 0ULL);
    for (unsigned a = 0; a < Side; ++a) {
        for (unsigned b = 0; b < Side; ++b) {
            unsigned p = a ^ b;
            unsigned found = Third;
            for (unsigned w = 0; w < Words; ++w) {
                uint64_t used = row_bits[a][w] | col_bits[b][w];
                if (can_pass && (w == (p >> 6)) && (a || b || p)) {
                    used |= (1ULL << (p & 63));
                }
                if (used != ~0ULL) {
                    unsigned bit = __builtin_ctzll(~used);
                    found = (w << 6) + bit;
                    break;
                }
            }
            if (found >= Third) return false;
            row_bits[a][found >> 6] |= (1ULL << (found & 63));
            col_bits[b][found >> 6] |= (1ULL << (found & 63));
            out[a][b] = static_cast<uint16_t>(found);
        }
    }
    return true;
}

static inline uint32_t pack_q(unsigned a, unsigned b, unsigned c) {
    return (a << 20) | (b << 10) | c;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    if (!solve_table(false, plain_tab) || !solve_table(true, pass_tab)) return 1;

    // Level 0..2 on [0, 1023]^3
    struct Sig02 { uint64_t lo = 0, hi = 0; };
    std::unordered_map<uint32_t, Sig02> s02;
    s02.reserve(6000000);
    auto add02 = [&](uint32_t q, unsigned bit) {
        auto& s = s02[q];
        if (bit < 64) s.lo |= (1ULL << bit);
        else s.hi |= (1ULL << (bit - 64));
    };
    for (unsigned a = 0; a < 1024; ++a)
        for (unsigned b = 0; b < 1024; ++b) {
            unsigned c = pass_tab[a][b];
            if (c < 1024) add02(pack_q(a, b, c), 0);
        }
    for (unsigned a = 0; a < 2048; ++a)
        for (unsigned b = 0; b < 2048; ++b) {
            unsigned c = pass_tab[a][b];
            if (c < 2048) {
                unsigned bit = 1 + ((3 - ((a & 1) * 2 + (b & 1))) * 2 + (c & 1));
                add02(pack_q(a >> 1, b >> 1, c >> 1), bit);
            }
        }
    for (unsigned a = 0; a < 4096; ++a)
        for (unsigned b = 0; b < 4096; ++b) {
            unsigned c = pass_tab[a][b];
            if (c < 4096) {
                unsigned pos = (15 - ((a & 3) * 4 + (b & 3))) * 4 + (c & 3);
                add02(pack_q(a >> 2, b >> 2, c >> 2), 9 + pos);
            }
        }

    struct Sig02Entry { uint64_t lo, hi; uint32_t q; };
    std::vector<Sig02Entry> v02;
    v02.reserve(s02.size() + 1);
    for (auto& kv : s02) v02.push_back({kv.second.lo, kv.second.hi, kv.first});
    uint32_t zero_q = pack_q(0, 0, 1023);
    for (unsigned z = 1023; z > 0; --z) {
        if (!s02.count(pack_q(0, 0, z))) { zero_q = pack_q(0, 0, z); break; }
    }
    v02.push_back({0ULL, 0ULL, zero_q});
    std::sort(v02.begin(), v02.end(), [](const Sig02Entry& x, const Sig02Entry& y) {
        if (x.lo != y.lo) return x.lo < y.lo;
        if (x.hi != y.hi) return x.hi < y.hi;
        return x.q < y.q;
    });

    std::vector<uint32_t> base_rep;
    base_rep.reserve(1200000);
    struct PairHash {
        size_t operator()(const std::pair<uint64_t, uint64_t>& p) const {
            uint64_t h = p.first ^ (p.second * 0x9e3779b97f4a7c15ULL);
            h ^= h >> 30; h *= 0xbf58476d1ce4e5b9ULL; return h ^ (h >> 27);
        }
    };
    std::unordered_map<std::pair<uint64_t, uint64_t>, uint32_t, PairHash> s02_to_id;
    s02_to_id.reserve(1500000);
    for (size_t i = 0; i < v02.size();) {
        uint32_t id = static_cast<uint32_t>(base_rep.size());
        base_rep.push_back(v02[i].q);
        s02_to_id[{v02[i].lo, v02[i].hi}] = id;
        size_t j = i + 1;
        while (j < v02.size() && v02[j].lo == v02[i].lo && v02[j].hi == v02[i].hi) ++j;
        i = j;
    }
    std::vector<Sig02Entry>().swap(v02);
    uint32_t zero_id = s02_to_id[{0ULL, 0ULL}];

    // Level 3 on [0, 511]^3
    struct BitHit { uint32_t q; uint16_t bit; };
    std::vector<BitHit> hits3;
    hits3.reserve(16777216);
    for (unsigned a = 0; a < 4096; ++a)
        for (unsigned b = 0; b < 4096; ++b) {
            unsigned c = pass_tab[a][b];
            if (c < 4096) {
                uint32_t q = pack_q(a >> 3, b >> 3, c >> 3);
                uint16_t pos = (63 - ((a & 7) * 8 + (b & 7))) * 8 + (c & 7);
                hits3.push_back({q, pos});
            }
        }
    std::sort(hits3.begin(), hits3.end(), [](const BitHit& x, const BitHit& y) { return x.q < y.q; });

    std::vector<uint32_t> q02_512;
    for (auto& kv : s02) {
        uint32_t q = kv.first;
        if ((q >> 20) < 512 && ((q >> 10) & 1023) < 512 && (q & 1023) < 512)
            q02_512.push_back(q);
    }
    std::sort(q02_512.begin(), q02_512.end());

    struct Rec3 { uint32_t k0; std::array<uint64_t, 8> w3; uint32_t q; };
    std::vector<Rec3> recs3;
    recs3.reserve(4000000);
    size_t i0 = 0, i3 = 0;
    while (i0 < q02_512.size() || i3 < hits3.size()) {
        uint32_t q = std::min(i0 < q02_512.size() ? q02_512[i0] : 0xFFFFFFFFu,
                              i3 < hits3.size() ? hits3[i3].q : 0xFFFFFFFFu);
        Rec3 r{}; r.q = q; r.k0 = zero_id;
        if (i0 < q02_512.size() && q02_512[i0] == q) {
            auto& sg = s02[q];
            r.k0 = s02_to_id[{sg.lo, sg.hi}];
            ++i0;
        }
        while (i3 < hits3.size() && hits3[i3].q == q) {
            uint16_t b = hits3[i3].bit;
            r.w3[b >> 6] |= (1ULL << (b & 63));
            ++i3;
        }
        recs3.push_back(r);
    }
    uint32_t zero_q512 = pack_q(0, 0, 511);
    for (unsigned z = 511; z > 0; --z) {
        uint32_t cand = pack_q(0, 0, z);
        if (!s02.count(cand) && !std::binary_search(hits3.begin(), hits3.end(), BitHit{cand, 0},
            [](const BitHit& a, const BitHit& b){ return a.q < b.q; })) {
            zero_q512 = cand; break;
        }
    }
    recs3.push_back(Rec3{zero_id, {}, zero_q512});
    std::vector<BitHit>().swap(hits3);
    std::vector<uint32_t>().swap(q02_512);

    std::sort(recs3.begin(), recs3.end(), [](const Rec3& x, const Rec3& y) {
        if (x.k0 != y.k0) return x.k0 < y.k0;
        if (x.w3 != y.w3) return x.w3 < y.w3;
        return x.q < y.q;
    });

    struct GroupOut { uint32_t parent_id; std::vector<uint32_t> reps; };
    std::vector<GroupOut> level3_groups;
    std::unordered_map<uint32_t, uint32_t> q_to_k1;
    q_to_k1.reserve(4000000);
    uint32_t next_k1 = static_cast<uint32_t>(base_rep.size());
    size_t extra3_cnt = 0;

    for (size_t i = 0; i < recs3.size();) {
        size_t j = i;
        std::vector<size_t> uniq_idx;
        while (j < recs3.size() && recs3[j].k0 == recs3[i].k0) {
            if (j == i || recs3[j].w3 != recs3[j - 1].w3) uniq_idx.push_back(j);
            ++j;
        }
        uint32_t k0 = recs3[i].k0;
        if (uniq_idx.size() > 1) {
            GroupOut go; go.parent_id = k0;
            for (size_t u = 0; u < uniq_idx.size(); ++u) {
                size_t s = uniq_idx[u];
                size_t e = (u + 1 < uniq_idx.size()) ? uniq_idx[u + 1] : j;
                uint32_t k1_id = next_k1++;
                go.reps.push_back(recs3[s].q);
                for (size_t p = s; p < e; ++p) q_to_k1[recs3[p].q] = k1_id;
            }
            extra3_cnt += go.reps.size() - 1;
            level3_groups.push_back(std::move(go));
        } else {
            for (size_t p = i; p < j; ++p) q_to_k1[recs3[p].q] = k0;
        }
        i = j;
    }
    std::vector<Rec3>().swap(recs3);
    uint32_t zero_k1 = q_to_k1.at(zero_q512);

    // Level 4 on the 3 arms [0,256)^2 x [0,512): EXACT 4096-bit deduplication!
    struct BitHit4 { uint32_t q; uint16_t bit; };
    std::vector<BitHit4> hits4;
    hits4.reserve(22000000);
    for (unsigned a16 = 0; a16 < 4096; ++a16) {
        unsigned a = a16 >> 4, u = a16 & 15;
        for (unsigned b16 = 0; b16 < 4096; ++b16) {
            unsigned c16 = pass_tab[a16][b16];
            if (c16 >= 8192) continue;
            unsigned b = b16 >> 4, v = b16 & 15;
            unsigned c = c16 >> 4, k = c16 & 15;
            hits4.push_back({pack_q(a, b, c), static_cast<uint16_t>(((15 - u) * 16 + (15 - v)) * 16 + k)});
        }
    }
    for (unsigned a16 = 0; a16 < 4096; ++a16) {
        unsigned a = a16 >> 4, u = a16 & 15;
        for (unsigned c16 = 0; c16 < 4096; ++c16) {
            unsigned b16 = pass_tab[a16][c16];
            if (b16 < 4096 || b16 >= 8192) continue;
            unsigned b = b16 >> 4, v = b16 & 15;
            unsigned c = c16 >> 4, k = c16 & 15;
            hits4.push_back({pack_q(a, b, c), static_cast<uint16_t>(((15 - u) * 16 + (15 - v)) * 16 + k)});
        }
    }
    for (unsigned b16 = 0; b16 < 4096; ++b16) {
        unsigned b = b16 >> 4, v = b16 & 15;
        for (unsigned c16 = 0; c16 < 4096; ++c16) {
            unsigned a16 = pass_tab[b16][c16];
            if (a16 < 4096 || a16 >= 8192) continue;
            unsigned a = a16 >> 4, u = a16 & 15;
            unsigned c = c16 >> 4, k = c16 & 15;
            hits4.push_back({pack_q(a, b, c), static_cast<uint16_t>(((15 - u) * 16 + (15 - v)) * 16 + k)});
        }
    }
    std::sort(hits4.begin(), hits4.end(), [](const BitHit4& x, const BitHit4& y) {
        if (x.q != y.q) return x.q < y.q;
        return x.bit < y.bit;
    });

    auto in_3_arms = [](uint32_t q) {
        unsigned a = q >> 20, b = (q >> 10) & 1023, c = q & 1023;
        return a < 512 && b < 512 && c < 512 && ((a >= 256) + (b >= 256) + (c >= 256) <= 1);
    };
    std::vector<uint32_t> active_arms;
    active_arms.reserve(q_to_k1.size());
    for (auto& kv : q_to_k1) if (in_3_arms(kv.first)) active_arms.push_back(kv.first);
    std::sort(active_arms.begin(), active_arms.end());

    // Build index range into hits4 for every active arm q!
    struct Rec4Ref {
        uint32_t k1;
        uint32_t hit_begin, hit_end;
        uint64_t h1, h2; // pre-filter only, exact compare below!
        uint32_t q;
    };
    std::vector<Rec4Ref> recs4;
    recs4.reserve(8000000);
    size_t ia = 0, ih = 0;
    while (ia < active_arms.size() || ih < hits4.size()) {
        uint32_t q = std::min(ia < active_arms.size() ? active_arms[ia] : 0xFFFFFFFFu,
                              ih < hits4.size() ? hits4[ih].q : 0xFFFFFFFFu);
        uint32_t k1 = zero_k1;
        if (ia < active_arms.size() && active_arms[ia] == q) { k1 = q_to_k1[q]; ++ia; }
        uint32_t hb = static_cast<uint32_t>(ih);
        uint64_t h1 = 14695981039346656037ULL, h2 = 0x9e3779b97f4a7c15ULL;
        while (ih < hits4.size() && hits4[ih].q == q) {
            uint16_t b = hits4[ih].bit;
            h1 = (h1 ^ b) * 1099511628211ULL;
            h2 = (h2 ^ (b * 0x9e3779b97f4a7c15ULL)) * 0xbf58476d1ce4e5b9ULL;
            ++ih;
        }
        recs4.push_back({k1, hb, static_cast<uint32_t>(ih), h1, h2, q});
    }
    // Add deterministic zero-sig4 arm representative
    uint32_t zero_arm_q = pack_q(0, 0, 511);
    for (unsigned z = 511; z > 0; --z) {
        uint32_t cand = pack_q(0, 0, z);
        if (!q_to_k1.count(cand) && !std::binary_search(hits4.begin(), hits4.end(), BitHit4{cand, 0},
            [](const BitHit4& a, const BitHit4& b){ return a.q < b.q; })) {
            zero_arm_q = cand; break;
        }
    }
    recs4.push_back({zero_k1, 0, 0, 14695981039346656037ULL, 0x9e3779b97f4a7c15ULL, zero_arm_q});

    auto exact_equal_hits = [&](const Rec4Ref& x, const Rec4Ref& y) {
        uint32_t lx = x.hit_end - x.hit_begin;
        uint32_t ly = y.hit_end - y.hit_begin;
        if (lx != ly) return false;
        for (uint32_t t = 0; t < lx; ++t) {
            if (hits4[x.hit_begin + t].bit != hits4[y.hit_begin + t].bit) return false;
        }
        return true;
    };
    auto exact_less_hits = [&](const Rec4Ref& x, const Rec4Ref& y) {
        if (x.k1 != y.k1) return x.k1 < y.k1;
        uint32_t lx = x.hit_end - x.hit_begin;
        uint32_t ly = y.hit_end - y.hit_begin;
        uint32_t lm = std::min(lx, ly);
        for (uint32_t t = 0; t < lm; ++t) {
            if (hits4[x.hit_begin + t].bit != hits4[y.hit_begin + t].bit)
                return hits4[x.hit_begin + t].bit < hits4[y.hit_begin + t].bit;
        }
        if (lx != ly) return lx < ly;
        return x.q < y.q;
    };

    std::sort(recs4.begin(), recs4.end(), exact_less_hits);

    std::vector<GroupOut> level4_groups;
    size_t extra4_cnt = 0;
    for (size_t i = 0; i < recs4.size();) {
        size_t j = i;
        std::vector<uint32_t> reps;
        while (j < recs4.size() && recs4[j].k1 == recs4[i].k1) {
            if (j == i || !exact_equal_hits(recs4[j], recs4[j - 1])) {
                reps.push_back(recs4[j].q);
            }
            ++j;
        }
        if (reps.size() > 1) {
            extra4_cnt += reps.size() - 1;
            level4_groups.push_back({recs4[i].k1, std::move(reps)});
        }
        i = j;
    }

    size_t total_bound = base_rep.size() + extra3_cnt + extra4_cnt;
    auto t1 = std::chrono::steady_clock::now();
    std::cout << "EXACT (zero-hash) 4096-table bound: " << total_bound
              << " = " << base_rep.size() << " + " << extra3_cnt << " + " << extra4_cnt
              << " (split3=" << level3_groups.size() << ", split4=" << level4_groups.size()
              << ") in " << std::chrono::duration<double>(t1 - t0).count() << "s\n";

    // Write compact binary witness file
    FILE* out = std::fopen("research-round-10-nov29/pass/witnesses_4096.bin", "wb");
    auto w32 = [&](uint32_t v) { std::fwrite(&v, 4, 1, out); };
    w32(0x34303936u); // magic "4096"
    w32(static_cast<uint32_t>(base_rep.size()));
    w32(static_cast<uint32_t>(level3_groups.size()));
    w32(static_cast<uint32_t>(level4_groups.size()));
    std::fwrite(base_rep.data(), 4, base_rep.size(), out);
    for (const auto& g : level3_groups) {
        w32(g.parent_id);
        w32(static_cast<uint32_t>(g.reps.size()));
        std::fwrite(g.reps.data(), 4, g.reps.size(), out);
    }
    for (const auto& g : level4_groups) {
        w32(g.parent_id);
        w32(static_cast<uint32_t>(g.reps.size()));
        std::fwrite(g.reps.data(), 4, g.reps.size(), out);
    }
    std::fclose(out);
    return 0;
}
