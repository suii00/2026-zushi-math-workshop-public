// Encode the 84 adjacent ordered pairs of Keränen's initial 85-letter block.
// Exactly one of the 12 images has length three; all other images have length two.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

struct Search {
    std::vector<int> source;
    std::array<int, 12> length{}, image{};
    std::string word, latest_word;
    std::vector<int> a{0}, b{0};
    uint64_t lost = 0, survived = 0, leaves = 0;

    explicit Search(int long_pair) {
        const std::string seed =
            "abcacdcbcdcadcdbdaba" "cabadbabcbdbcbacbcdcacbabd"
            "abacadcbcdcac" "dbcbacbcdcacdcbdcdadbdcbca";
        assert(seed.size() == 85);
        for (size_t i = 1; i < seed.size(); ++i) {
            int x = seed[i - 1] - 'a', y = seed[i] - 'a';
            assert(x != y);
            source.push_back(3 * x + y - (y > x));
        }
        length.fill(2);
        if (long_pair >= 0) length.at(long_pair) = 3;
        image.fill(-1);
    }

    bool append(int letter) {
        word.push_back('a' + letter);
        a.push_back(a.back() + (letter == 0));
        b.push_back(b.back() + (letter == 1));
        int end = word.size();
        for (int h = 2; 2 * h <= end; ++h) {
            if (a[end] + a[end - 2*h] != 2*a[end-h] ||
                b[end] + b[end - 2*h] != 2*b[end-h]) continue;
            auto left = word.substr(end-2*h, h), right = word.substr(end-h, h);
            std::sort(left.begin(), left.end());
            std::sort(right.begin(), right.end());
            assert(left == right);
            if (end > static_cast<int>(latest_word.size())) latest_word = word;
            return false;
        }
        return true;
    }

    void run(size_t i, uint64_t completions) {
        if (i == source.size()) { survived += completions; return; }
        int pair = source[i], old = image[pair], size = length[pair];
        int n = size == 2 ? 9 : 27;
        int lo = old < 0 ? 0 : old, hi = old < 0 ? n : old + 1;
        if (old < 0) { assert(completions % n == 0); completions /= n; }
        for (int x = lo; x < hi; ++x) {
            image[pair] = x;
            size_t previous = word.size();
            bool ok = true;
            for (int div = n / 3; div; div /= 3) {
                if (!append(x / div % 3)) { ok = false; break; }
            }
            if (ok) run(i + 1, completions);
            else { lost += completions; ++leaves; }
            word.resize(previous);
            a.resize(previous + 1); b.resize(previous + 1);
        }
        image[pair] = old;
    }
};

int main() {
    const std::string letters="abcd";
    for (int long_pair = -1; long_pair < 12; ++long_pair) {
        Search s(long_pair);
        uint64_t count = 1;
        for (int k : s.length) count *= k == 2 ? 9 : 27;
        s.run(0, count);
        assert(s.lost + s.survived == count);
        std::string pair = "uniform";
        if (long_pair >= 0) {
            int left = long_pair / 3, right = long_pair % 3;
            if (right >= left) ++right;
            pair = letters.substr(left,1) + letters[right];
        }
        std::cout << pair << " assignments=" << count << " rejected=" << s.lost
                  << " survived=" << s.survived << " pruned_prefixes=" << s.leaves
                  << " latest=" << s.latest_word.size() << " witness=" << s.latest_word << '\n';
    }
}
