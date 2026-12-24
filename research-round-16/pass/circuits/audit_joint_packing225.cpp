// Independent exact finite packing of signed binary supports in 60 columns.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <optional>
#include <set>
#include <unordered_map>
#include <vector>

namespace {
constexpr int modulus = 225;
constexpr int width = 60;
using Mask = std::uint64_t;
constexpr Mask full = (Mask{1} << width) - 1;
const auto weights = [] {
    std::array<int, width> result{};
    result[0] = 1;
    for (int i = 1; i < width; ++i) result[i] = 2 * result[i - 1] % modulus;
    return result;
}();

std::optional<Mask> positive_bits(Mask support) {
    for (Mask signs = support;; signs = (signs - 1) & support) {
        int coefficient = 0;
        for (Mask bits = support; bits; bits &= bits - 1) {
            const int i = std::countr_zero(bits);
            coefficient += (signs & (Mask{1} << i)) ? weights[i] : -weights[i];
        }
        if ((coefficient - 1) % modulus == 0) return signs;
        if (!signs) break;
    }
    return std::nullopt;
}

struct Packing {
    std::array<std::vector<Mask>, width> supports;
    std::unordered_map<Mask, int> evaluated;

    void generate(Mask available, Mask chosen, int limit) {
        const int size = std::popcount(chosen);
        if (size >= 3 && positive_bits(chosen)) {
            supports[std::countr_zero(chosen)].push_back(chosen);
        }
        if (size == limit) return;
        while (available) {
            const Mask next = available & -available;
            available ^= next;
            generate(available, chosen | next, limit);
        }
    }

    int maximum(Mask available) {
        if (std::popcount(available) < 3) return 0;
        if (auto previous = evaluated.find(available); previous != evaluated.end()) {
            return previous->second;
        }
        const int first = std::countr_zero(available);
        const int bound = std::popcount(available) / 3;
        int result = 0;
        for (Mask test : supports[first]) {
            if ((test & available) == test) {
                result = std::max(result, 1 + maximum(available ^ test));
                if (result == bound) break;
            }
        }
        if (result < bound) result = std::max(result, maximum(available ^ (Mask{1} << first)));
        evaluated.emplace(available, result);
        return result;
    }

    std::vector<Mask> example(Mask available) {
        if (!maximum(available)) return {};
        const int first = std::countr_zero(available);
        for (Mask test : supports[first]) {
            if ((test & available) == test && 1 + maximum(available ^ test) == maximum(available)) {
                auto result = example(available ^ test);
                result.push_back(test);
                return result;
            }
        }
        return example(available ^ (Mask{1} << first));
    }
};

struct Audit {
    int cases = 0;
    int best = 0;
    std::vector<Mask> example;

    void inspect(const std::vector<Mask>& seed) {
        Mask occupied = 0;
        for (Mask mask : seed) occupied |= mask;
        const Mask remaining = full ^ occupied;
        const int slack = std::popcount(remaining) - 3 * (27 - int(seed.size()));
        assert(slack >= 0);
        Packing packing;
        packing.generate(remaining, 0, 3 + slack);
        const int size = seed.size() + packing.maximum(remaining);
        assert(size < 27);
        if (size > best) {
            best = size;
            example = seed;
            const auto rest = packing.example(remaining);
            example.insert(example.end(), rest.begin(), rest.end());
        }
        ++cases;
    }

    void choose_pairs(const std::vector<Mask>& pairs, unsigned start, int omitted,
                      std::vector<Mask>& seed) {
        if (start == pairs.size()) {
            if (!omitted) inspect(seed);
            return;
        }
        if (omitted) choose_pairs(pairs, start + 1, omitted - 1, seed);
        if (pairs.size() - start > static_cast<unsigned>(omitted)) {
            seed.push_back(pairs[start]);
            choose_pairs(pairs, start + 1, omitted, seed);
            seed.pop_back();
        }
    }
};
}  // namespace

int main() {
    assert(weights.back() * 2 % modulus == 1);
    std::set<int> normalized;
    for (int w : weights) {
        normalized.insert(w);
        normalized.insert(modulus - w);
    }
    for (int i = 1; i < modulus; ++i) assert(normalized.contains(i) == (std::gcd(i, modulus) == 1));
    assert(normalized.size() == 120);

    Mask singles = 0;
    std::vector<Mask> pairs;
    Mask doubled = 0;
    for (int i = 0; i < width; ++i) {
        if (positive_bits(Mask{1} << i)) singles |= Mask{1} << i;
        for (int j = i + 1; j < width; ++j) {
            const Mask support = (Mask{1} << i) | (Mask{1} << j);
            if (positive_bits(support)) {
                assert(!(doubled & support));
                doubled |= support;
                pairs.push_back(support);
            }
        }
    }
    assert(singles == 1 && pairs.size() == 22);
    std::cout << "units " << normalized.size() << ", disjoint pairs " << pairs.size() << '\n';
    Audit audit;
    for (int single : {0, 1}) {
        auto allowed = pairs;
        std::vector<Mask> seed;
        if (single) {
            std::erase_if(allowed, [singles](Mask p) { return p & singles; });
            seed.push_back(singles);
        }
        assert(allowed.size() == static_cast<unsigned>(22 - single));
        for (int omitted = 0; omitted <= 1 + single; ++omitted) {
            const int previous = audit.cases;
            audit.choose_pairs(allowed, 0, omitted, seed);
            std::cout << "singleton " << single << ", omitted pairs " << omitted
                      << ", verified cases " << audit.cases - previous << '\n';
        }
    }
    assert(audit.cases == 255 && audit.best == 26 && audit.example.size() == 26);
    Mask used = 0;
    bool first_support = true;
    for (Mask support : audit.example) {
        assert(!(used & support));
        used |= support;
        const Mask signs = positive_bits(support).value();
        if (!first_support) std::cout << ' ';
        first_support = false;
        std::cout << '[';
        for (Mask bits = support; bits; bits &= bits - 1) {
            const int i = std::countr_zero(bits);
            if (bits != support) std::cout << ',';
            std::cout << ((signs & (Mask{1} << i)) ? i + 1 : -i - 1);
        }
        std::cout << ']';
    }
    std::cout << "\nmaximum " << audit.best << ", used columns " << std::popcount(used) << '\n';
}
