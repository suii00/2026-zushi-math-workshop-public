// Independently decide existence of an admissible pair code on a seed prefix.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>

class PrefixSearch {
    const std::string seed = "abcacdcbcdcadcdbdaba" "cabadbabcbdbcbacbcdcacbabd"
                             "abacadcbcdcac" "dbcbacbcdcacdcbdcdadbdcbca";
    int end;
    std::array<std::string, 16> image;
    std::string output;
    std::uint64_t prefixes = 0;

    bool legal_suffix() const {
        // An abelian comparison of equally long ternary words can be made by
        // encoding counts A+256*B. No half-word here can reach length 256.
        auto weight = [](char c) { return c == 'a' ? 1 : c == 'b' ? 256 : 0; };
        int difference = 0;
        int n = int(output.size());
        for (int h = 1; 2 * h <= n; ++h) {
            difference += 2 * weight(output[n-h]) - weight(output[n-2*h+1]) - weight(output[n-2*h]);
            if (h >= 2 && difference == 0) return false;
        }
        return true;
    }

    bool fresh_block(int pos, int key, int start, char next_colour) {
        // Choose block termination separately after each admissible new letter.
        // The ordered introductions a,b,c select one representative under colour relabeling.
        for (char letter='a'; letter<=std::min(next_colour, 'c'); ++letter) {
            output.push_back(letter);
            if (legal_suffix()) {
                char next = std::max(next_colour, char(letter+1));
                image[key] = output.substr(start);
                if (visit(pos+1, next)) return true;
                image[key].clear();
                if (output.size()-start < 3 && fresh_block(pos, key, start, next)) return true;
            }
            output.pop_back();
        }
        return false;
    }

    bool visit(int pos, char next_colour) {
        ++prefixes;
        if (pos==end) return true;
        int key = 4 * (seed[pos]-'a') + seed[pos+1]-'a';
        int start = int(output.size());
        if (image[key].empty()) return fresh_block(pos, key, start, next_colour);
        for (char c : image[key]) {
            output.push_back(c);
            if (!legal_suffix()) { output.resize(start); return false; }
        }
        if (visit(pos+1, next_colour)) return true;
        output.resize(start);
        return false;
    }
public:
    explicit PrefixSearch(int length) : end(length) {}
    void check() {
        bool result = visit(0,'a');
        std::cout << "edges " << end << " surviving_code " << std::boolalpha << result
                  << " explored_prefixes " << prefixes;
        if (result) std::cout << " output " << output;
        std::cout << '\n';
    }
};

int main() {
    for (int n : {34, 35}) PrefixSearch(n).check();
}
