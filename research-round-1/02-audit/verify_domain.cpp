// Check the Gale's Nim DFA bound on the promise 3 <= a < b < c < d.
// Compile as C++17 with assertions enabled. All signatures are compared exactly.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <string>
#include <vector>

using Heaps = std::array<unsigned, 4>;
using Signature = std::vector<unsigned>;
using SignatureList = std::vector<const Signature*>;
constexpr unsigned limit = 1024;

// Values attainable as the fourth heap after reducing one fixed heap.
// For each fixed pair, keep the completions of earlier sorted triples.
class Completions {
    using Row = std::array<std::uint64_t, limit / 64>;
    std::vector<Row> pairs;

    Row& row(unsigned a, unsigned b) {
        return pairs[b * (b + 1) / 2 + a];
    }

public:
    Completions() : pairs(limit * (limit + 1) / 2) {
        for (unsigned b = 1; b < limit; ++b) {
            for (unsigned a = 1; a <= b; ++a) {
                const unsigned value = 1 + ((a - 1) ^ (b - 1));
                if (value < limit) row(a, b)[value / 64] |= UINT64_C(1) << (value % 64);
            }
        }
    }

    unsigned next(unsigned a, unsigned b, unsigned c) {
        Row& ab = row(a, b);
        Row& ac = row(a, c);
        Row& bc = row(b, c);
        for (unsigned j = 0; j < ab.size(); ++j) {
            const auto unused = ~(ab[j] | ac[j] | bc[j]);
            if (unused == 0) continue;
            const unsigned bit = __builtin_ctzll(unused);
            const auto chosen = UINT64_C(1) << bit;
            ab[j] |= chosen;
            ac[j] |= chosen;
            bc[j] |= chosen;
            return 64 * j + bit;
        }
        return limit;
    }
};

struct PrefixGroup {
    unsigned width, suffix_width, first_count;
    std::vector<Signature> signatures;

    PrefixGroup(unsigned w, unsigned t, unsigned first)
        : width(w), suffix_width(t), first_count(first), signatures(first << (3 * w)) {}

    void record(const Heaps& x) {
        const unsigned base = 1u << width;
        const unsigned first = x[0] & (base - 1);
        if (first >= first_count) return;
        Heaps q;
        for (unsigned i = 0; i < 4; ++i) q[i] = x[i] >> width;
        if (!(0 < q[0] && q[0] < q[1] && q[1] < q[2] && q[2] < q[3])) return;
        if ((q[3] >> (suffix_width - 1)) != 1) return;
        unsigned prefix = first;
        for (unsigned i = 1; i < 4; ++i) prefix = (prefix << width) | (x[i] & (base - 1));
        // q[0] is the most significant component so its lower bound is a suffix
        // of the sorted signature. The width of each component is always five.
        signatures[prefix].push_back((q[0] << 15) | (q[1] << 10) | (q[2] << 5) | q[3]);
    }
};

bool before(const Signature* a, const Signature* b) { return *a < *b; }

SignatureList distinct(std::vector<PrefixGroup>& groups) {
    SignatureList signatures;
    for (auto& group : groups) {
        for (auto& s : group.signatures) {
            std::sort(s.begin(), s.end());
            signatures.push_back(&s);
        }
    }
    std::sort(signatures.begin(), signatures.end(), before);
    signatures.erase(std::unique(signatures.begin(), signatures.end(),
        [](auto a, auto b) { return *a == *b; }), signatures.end());
    return signatures;
}

unsigned projected_matches(const Signature& special, const SignatureList& pool) {
    constexpr unsigned floor = 2u << 15;
    const auto first = std::lower_bound(special.begin(), special.end(), floor);
    return std::count_if(pool.begin(), pool.end(), [&](const Signature* other) {
        const auto left = std::lower_bound(other->begin(), other->end(), floor);
        return std::equal(first, special.end(), left, other->end());
    });
}

// Write one bit per width-six prefix. For each new signature keep its first
// prefix in the existing index order (the first coordinate is most significant).
bool write_representatives(const char* path, const PrefixGroup& sample,
                           const SignatureList& additions) {
    std::vector<unsigned char> mask((sample.signatures.size() + 7) / 8);
    std::vector<bool> used(additions.size());
    for (unsigned i = 0; i < sample.signatures.size(); ++i) {
        const auto& signature = sample.signatures[i];
        const auto it = std::lower_bound(additions.begin(), additions.end(), &signature, before);
        if (it == additions.end() || **it != signature) continue;
        const auto rank = static_cast<std::size_t>(it - additions.begin());
        if (!used[rank]) {
            used[rank] = true;
            mask[i / 8] |= static_cast<unsigned char>(1u << (i % 8));
        }
    }
    assert(std::all_of(used.begin(), used.end(), [](bool b) { return b; }));
    std::ofstream output(path, std::ios::binary);
    output.write(reinterpret_cast<const char*>(mask.data()), mask.size());
    output.close();
    return bool(output);
}

int main(int argc, char** argv) {
    if (!(argc == 1 || (argc == 3 && std::string(argv[1]) == "--representatives"))) {
        std::cerr << "Usage: verify_domain [--representatives output.bin]\n";
        return 2;
    }
    std::vector<PrefixGroup> five, four, sample;
    for (unsigned w = 1; w <= 5; ++w) {
        five.emplace_back(w, 5, 1u << w);
        four.emplace_back(w, 4, 1u << w);
    }
    sample.emplace_back(6, 4, 16);

    Completions completions;
    std::uint64_t positive_losing = 0;
    for (unsigned a = 1; a < limit; ++a) {
        for (unsigned b = a; b < limit; ++b) {
            for (unsigned c = b; c < limit; ++c) {
                const unsigned d = completions.next(a, b, c);
                if (d < c || d >= limit) continue;
                ++positive_losing;
                const Heaps heaps{a, b, c, d};
                for (auto& group : five) group.record(heaps);
                for (auto& group : four) group.record(heaps);
                sample.front().record(heaps);
            }
        }
    }
    auto old_five = distinct(five);
    auto old_four = distinct(four);
    auto sampled_four = distinct(sample);
    SignatureList additions;
    std::set_difference(sampled_four.begin(), sampled_four.end(), old_four.begin(), old_four.end(),
                        std::back_inserter(additions), before);
    assert(positive_losing == 38236185 && old_five.size() == 1118480);
    assert(old_four.size() == 558671 && sampled_four.size() == 482090 && additions.size() == 417517);

    // Exactly eight prefixes (width 1, lowest bit of the smallest heap 0)
    // can produce a heap of size 2. Use only q[0] >= 2 for those comparisons.
    for (unsigned i = 0; i < 8; ++i) {
        const auto old_matches = projected_matches(five.front().signatures[i], old_five);
        const auto new_matches = projected_matches(four.front().signatures[i], additions);
        std::cout << "prefix=" << i << " restricted_old_matches=" << old_matches
                  << " restricted_new_matches=" << new_matches << '\n';
        assert(old_matches == 1 && new_matches == 0);
    }
    std::cout << "positive_P=" << positive_losing << " old_five=" << old_five.size()
              << " old_four=" << old_four.size() << " sampled_four=" << sampled_four.size()
              << " added=" << additions.size() << " strict_lower_bound="
              << old_five.size() + additions.size() << '\n';
    if (argc == 3 && !write_representatives(argv[2], sample.front(), additions)) {
        std::cerr << "Could not write representatives\n";
        return 1;
    }
}
