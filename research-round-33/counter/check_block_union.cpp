// 問題13　ブロックグラフ上の二局の和集合。標準 C++20 のみ。
#include <array>
#include <string>

namespace {
const std::array<std::string, 11> words = {
    "", "D", "U", "DC", "DD", "DL", "DU", "UC", "UL", "DDC", "DUC"
};
}

#include "block_union.hpp"

namespace {
void verify_edges(const Families& data, bool same) {
    auto one = opening(same, words), two = opening(true, words);
    int bound = same ? -1 : 0;
    auto first = triple_opening(one), second = triple_opening(two);
    cout << "openings " << one.size() << ' ' << two.size() << ' '
         << first.size() << ' ' << second.size() << '\n';
    int bridges = 0, larger = 0, mixed = 0, repair = 0;
    for (auto& x : data.f) for (auto& y : data.f) {
        assert(good(x, y, one, two, bound));
        ++bridges;
    }
    for (auto& z : data.r) {
        vector<Table> side;
        for (auto& x : data.f) side.push_back(combine(x, z, Join::anchored));
        for (size_t i = 0; i < data.f.size(); ++i) for (size_t j = 0; j < data.f.size(); ++j) {
            const auto& x = data.f[i];
            const auto& y = data.f[j];
            ++larger;
            if (good(side[i], y, one, two, bound) || good(x, side[j], one, two, bound)) continue;
            ++mixed;
            bool valid = false;
            for (int p = 0; p < 4; ++p) for (int q = 0; q < 4; ++q) if (!(p & q))
                valid |= best3(x, y, z, p, q, first, second) >= bound;
            if (valid) continue;
            // 空語で終局を取れる両端はともに一点。残りの境界は必須。
            assert(x.row[3].at(0, 0) != none && y.row[3].at(0, 0) != none && z.e == 1);
            ++repair;
        }
    }
    cout << "edges " << bridges << ' ' << larger << ' ' << mixed << ' ' << repair << '\n';
}
}  // namespace

int main() {
    setup();
    Families data;
    data.generate();
    data.check();
    verify_edges(data, false);  // 一穴と二穴
    verify_edges(data, true);   // 両局とも同じ二穴
}
