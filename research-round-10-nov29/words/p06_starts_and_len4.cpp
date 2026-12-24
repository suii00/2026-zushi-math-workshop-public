// Problem 06 fast verification (<5s):
// 1) Exact len <= 2 minimal failing edge window L*(s) across ALL starts s = 0..66 of Keranen's 85-letter seed.
// 2) Exact len == 1..2 extension / len <= 4 bounded probe (5M node cap) at s=0, edges=35..84.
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

class Searcher {
    std::string word;
    int max_len;
    int end_edges;
    int allow_len4_budget;
    int used_len4 = 0;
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
        int cur_len = static_cast<int>(output.size()) - start + 1;
        bool took4 = (cur_len == 4);
        if (took4) {
            if (used_len4 >= allow_len4_budget) return false;
            ++used_len4;
        }
        for (char letter = 'a'; letter <= std::min(next_colour, 'c'); ++letter) {
            output.push_back(letter);
            if (legal_suffix()) {
                char next = std::max(next_colour, static_cast<char>(letter + 1));
                image[key] = output.substr(start);
                if (visit(pos + 1, next)) return true;
                if (aborted) { output.pop_back(); if (took4) --used_len4; return false; }
                image[key].clear();
                int next_len = static_cast<int>(output.size()) - start + 1;
                if (next_len <= max_len && (next_len < 4 || used_len4 < allow_len4_budget)) {
                    if (fresh_block(pos, key, start, next)) return true;
                    if (aborted) { output.pop_back(); if (took4) --used_len4; return false; }
                }
            }
            output.pop_back();
        }
        if (took4) --used_len4;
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
    Searcher(std::string w, int ml, int ee, int len4_cap, uint64_t b)
        : word(std::move(w)), max_len(ml), end_edges(ee), allow_len4_budget(len4_cap), budget(b) {}

    int run(std::string& out_w, uint64_t& out_vis) {
        bool ok = visit(0, 'a');
        out_w = output;
        out_vis = visited;
        if (aborted) return -1;
        return ok ? 1 : 0;
    }
};

int main() {
    // 1) Exact len <= 2 across ALL starts s = 0..66 (guaranteed exhaustive, no budget hits)
    int min2 = 999, max2 = 0, min_s = -1, max_s = -1, surv2 = 0, ab2 = 0;
    for (int s = 0; s + 18 <= static_cast<int>(SEED.size()) - 1; ++s) {
        std::string sub = SEED.substr(s);
        int me = static_cast<int>(sub.size()) - 1;
        int fail = -1;
        for (int ee = 5; ee <= me; ++ee) {
            std::string ow; uint64_t vis = 0;
            int r = Searcher(sub, 2, ee, 0, 10000000ULL).run(ow, vis);
            if (r == 0) { fail = ee; break; }
            if (r == -1) { ++ab2; break; }
        }
        if (fail == -1) ++surv2;
        else {
            if (fail < min2) { min2 = fail; min_s = s; }
            if (fail > max2) { max2 = fail; max_s = s; }
            if (s < 10 || fail == min2 || fail == max2) {
                std::cout << "len<=2 start=" << s << " fail_edges=" << fail << "\n";
            }
        }
    }
    std::cout << "Summary len<=2 (s=0..66): min_fail=" << min2 << " (at s=" << min_s
              << "), max_fail=" << max2 << " (at s=" << max_s
              << "), surv=" << surv2 << ", aborts=" << ab2 << "\n";

    // 2) Bounded len<=4 probe at s=0, edges=35 (5M node cap)
    std::string ow; uint64_t vis = 0;
    int r4 = Searcher(SEED, 4, 35, 1, 5000000ULL).run(ow, vis);
    std::cout << "len<=4 (cap4=1) s=0 edges=35: res=" << r4 << " visited=" << vis << "\n";
    return 0;
}
