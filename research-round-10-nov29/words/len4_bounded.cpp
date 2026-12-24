// Problem 06 Part 2: Search pair codes of lengths 1..4 on SEED[0..] (35 edges and beyond)
// with an explicit node budget so we record exact survival or node-budget checkpoint.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>

static const std::string SEED =
    "abcacdcbcdcadcdbdaba"
    "cabadbabcbdbcbacbcdcacbabd"
    "abacadcbcdcac"
    "dbcbacbcdcacdcbdcdadbdcbca";

class BoundedSearcher {
    std::string word;
    int max_len;
    int end_edges;
    uint64_t budget;
    std::array<std::string, 16> image;
    std::string output;
    uint64_t visited = 0;
    bool aborted = false;

    bool legal_suffix() const {
        auto weight = [](char c) -> int { return c == 'a' ? 1 : (c == 'b' ? 1024 : 0); };
        int diff = 0;
        int n = static_cast<int>(output.size());
        for (int h = 1; 2 * h <= n; ++h) {
            diff += 2 * weight(output[n - h]) - weight(output[n - 2 * h + 1]) - weight(output[n - 2 * h]);
            if (h >= 2 && diff == 0) return false;
        }
        return true;
    }

    bool fresh_block(int pos, int key, int start, char next_colour) {
        // Order longest-first (or shortest-first) — wait: try length 4..1 vs 1..4!
        // Here try standard shortest-first, and also try a second run longest-first if needed!
        for (char letter = 'a'; letter <= std::min(next_colour, 'c'); ++letter) {
            output.push_back(letter);
            if (legal_suffix()) {
                char next = std::max(next_colour, static_cast<char>(letter + 1));
                image[key] = output.substr(start);
                if (visit(pos + 1, next)) return true;
                if (aborted) { output.pop_back(); return false; }
                image[key].clear();
                if (static_cast<int>(output.size()) - start < max_len &&
                    fresh_block(pos, key, start, next)) {
                    return true;
                }
                if (aborted) { output.pop_back(); return false; }
            }
            output.pop_back();
        }
        return false;
    }

    bool visit(int pos, char next_colour) {
        if (++visited > budget) { aborted = true; return false; }
        if (pos == end_edges) return true;
        int key = 4 * (word[pos] - 'a') + (word[pos + 1] - 'a');
        int start = static_cast<int>(output.size());
        if (image[key].empty()) return fresh_block(pos, key, start, next_colour);
        for (char c : image[key]) {
            output.push_back(c);
            if (!legal_suffix()) { output.resize(start); return false; }
        }
        if (visit(pos + 1, next_colour)) return true;
        output.resize(start);
        return false;
    }

public:
    BoundedSearcher(std::string w, int ml, int ee, uint64_t b)
        : word(std::move(w)), max_len(ml), end_edges(ee), budget(b) {}

    void run() {
        bool ok = visit(0, 'a');
        std::cout << "max_len=" << max_len << " edges=" << end_edges
                  << " found=" << std::boolalpha << ok
                  << " aborted=" << aborted << " visited=" << visited;
        if (ok) {
            std::cout << " out_len=" << output.size() << " output=" << output << "\n  codes:";
            for (int k = 0; k < 16; ++k)
                if (!image[k].empty())
                    std::cout << " " << char('a' + k / 4) << char('a' + k % 4) << "->" << image[k];
        }
        std::cout << "\n";
    }
};

int main() {
    for (int ee : {35, 38, 42, 50, 65, 84}) {
        BoundedSearcher(SEED, 4, ee, 100000000ULL).run();
    }
    return 0;
}
