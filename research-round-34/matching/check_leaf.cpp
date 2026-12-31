// 白黒間が森で、各木に高々一つ黒い葉、他の黒の白次数は二。
// C++20、外部入力なし。
#include "forest_tables.hpp"

namespace {
constexpr int P = kinds, M = P + 1, total = M + 1;
using Sets = array<Family, total>;
constexpr array<array<int, 3>, 8> actions{{
    {W, B, W}, {F, W, B}, {B, W, Z}, {F, Z, F},
    {W, M, P}, {F, P, M}, {B, P, Z}, {W, F, P}
}};

// 黒同士の辺の右側にだけ使う。全体の根の評価はこの処理の前。
Table child(Table p) {
    drop_star(p);
    p.tag.clear();
    return p;
}

Sets generate() {
    Sets rows;
    rows[W] = {white};
    rows[F] = {black};
    Sets fresh = rows;
    for (int g = 0; g < 150; ++g) {
        Sets next;
        bool changed = false;
        auto insert = [&](int z, const Table& t) {
            if (!covered(rows[z], t) && keep(next[z], t)) changed = true;
        };
        for (auto [x, y, z] : actions) {
            auto test = [&](const Table& a, const Table& b) {
                auto t = combine(a, b, z == F ? F : W);
                if (z == P || z == M) t.tag.clear();
                if (z == B || z == Z) insert(Z, child(t));
                if (z != Z) insert(z, t);
            };
            for (const auto& a : fresh[x]) for (const auto& b : rows[y]) test(a, b);
            for (const auto& a : rows[x]) for (const auto& b : fresh[y]) test(a, b);
        }
        if (!changed) break;
        for (int i = 0; i < total; ++i)
            for (const auto& t : next[i]) keep(rows[i], t);
        fresh = std::move(next);
    }
    return rows;
}

void verify(const Sets& rows) {
    truncate_values = false;
    assert(covered(rows[W], white) && covered(rows[F], black));
    long long checks = 0;
    array<array<int, 3>, 4> low;
    for (auto& r : low) r.fill(1000);
    int empty = 1000;
    auto inspect = [&](const Table& p, int type) {
        int j = 0;
        for (int s : {0, 1, -1}) {
            low[type][j] = min(low[type][j], margin(p, s));
            ++j;
        }
        if (type >= 2) {
            // c_0 は U と UCU で -10、UL で 0。
            int guarantee = max({add(p.f[slot("U*")], 10), add(p.f[slot("UCU*")], 10),
                                 p.f[slot("UL*")]});
            // U* と UL* だけは、個別欄のほかに和の欄も用意されている。
            static const int joint = pair_slot(slot("U*"), slot("UL*"));
            assert(joint >= singles && joint < slots);
            guarantee = max(guarantee, half(add(p.f[joint], 10)));
            empty = min(empty, guarantee);
        }
    };
    for (const auto& t : rows[W]) if (t.tag != "w") inspect(t, 0);
    for (const auto& t : rows[P]) inspect(t, 1);
    for (auto [x, y, z] : actions) {
        for (const auto& a : rows[x]) for (const auto& b : rows[y]) {
            Table p = combine(a, b, z == F ? F : W);
            if (z == P || z == M) p.tag.clear();
            if (z == B || z == Z) {
                inspect(p, z == B ? 3 : 2);
                assert(covered(rows[Z], child(p)));
                ++checks;
            }
            if (z != Z) {
                assert(covered(rows[z], p));
                ++checks;
            }
        }
    }
    cout << "checks " << checks << '\n';
    constexpr array<array<int, 3>, 4> required{{
        {1, 6, 7}, {3, 5, 10}, {4, 10, 16}, {4, 8, 14}
    }};
    for (int j = 0; j < 4; ++j) {
        cout << "margins " << j;
        for (int i = 0; i < 3; ++i) {
            assert(low[j][i] >= required[j][i] && low[j][i] < 1000);
            cout << ' ' << low[j][i];
        }
        cout << '\n';
    }
    assert(empty >= 4 && empty < 1000);
    cout << "black empty " << empty << endl;
}
}

#ifndef LEAF_TABLES_ONLY
int main() {
    make_rules();
    make_tags();
    white = vertex(2, -8);
    black = vertex(7, 2);
    white.tag = "w";
    black.tag = "b";
    const auto rows = generate();
    cout << "tables";
    for (const auto& f : rows) cout << ' ' << f.size();
    cout << endl;
    verify(rows);
}
#endif
