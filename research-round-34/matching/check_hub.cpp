// 白黒間の各木で、次数二とは限らない黒点を一つまで許す。
// C++20、外部入力なし。第34巡の共通の同期を使う。
#include "forest_tables.hpp"

namespace {
constexpr int P = kinds, M = P + 1, H = M + 1, total = H + 1;
using Sets = array<Family, total>;
constexpr array<array<int, 3>, 10> actions{{
    {F, Z, F}, {W, B, W}, {F, W, B}, {B, W, H}, {H, W, H},
    {W, H, P}, {W, M, P}, {F, P, M}, {B, P, Z}, {W, F, P}
}};
const string seven = "w(b(w(b(w))(b(w))))";
const string fifteen = "w(b(" + arm + "))";

void extra_tags() {
    for (const auto& tree : {seven, fifteen}) {
        for (size_t i = 0; i < tree.size(); ++i) {
            if (tree[i] != 'w' && tree[i] != 'b') continue;
            int depth = 0;
            for (size_t j = i; j < tree.size(); ++j) {
                depth += (tree[j] == '(') - (tree[j] == ')');
                if (depth < 0) break;
                if (depth == 0) tags.insert(tree.substr(i, j + 1 - i));
            }
        }
    }
    assert(tags.contains(arm) && tags.contains(seven) && tags.contains(fifteen));
}

Table product(const Table& a, const Table& b, int z) {
    Table p = combine(a, b, z == F ? F : W);
    static const int d = slot("D");
    if (p.tag == seven) p.f[d] = max(p.f[d], 4);
    if (p.tag == fifteen) p.f[d] = max(p.f[d], 10);
    return p;
}

Table child(Table p) {
    drop_star(p);
    p.tag.clear();
    return p;
}

bool final_black(int z) { return z == B || z == H || z == Z; }

Sets generate() {
    Sets rows;
    rows[W] = {white};
    rows[F] = {black};
    Sets fresh = rows;
    for (int stage = 0; stage < 160; ++stage) {
        Sets next;
        bool changed = false;
        auto insert = [&](int z, const Table& p) {
            if (!covered(rows[z], p) && keep(next[z], p)) changed = true;
        };
        for (auto [x, y, z] : actions) {
            auto test = [&](const Table& a, const Table& b) {
                auto p = product(a, b, z);
                if (final_black(z)) insert(Z, child(p));
                if (z != Z) insert(z, p);
            };
            for (const auto& a : fresh[x]) for (const auto& b : rows[y]) test(a, b);
            for (const auto& a : rows[x]) for (const auto& b : fresh[y]) test(a, b);
        }
        if (!changed) break;
        for (int z = 0; z < total; ++z)
            for (const auto& p : next[z]) keep(rows[z], p);
        fresh = std::move(next);
    }
    return rows;
}

void verify(const Sets& rows) {
    truncate_values = false;
    assert(covered(rows[W], white) && covered(rows[F], black));
    long long checks = 0;
    array<array<int, 3>, 3> low;
    for (auto& a : low) a.fill(1000);
    int empty = 1000;
    auto inspect = [&](const Table& t, int type) {
        for (int j = 0; j < 3; ++j)
            low[type][j] = min(low[type][j], margin(t, array{0, 1, -1}[j]));
        if (type == 2) {
            static const int u = slot("U*"), l = slot("UL*"), v = slot("UCU*");
            static const int pair_sum = pair_slot(u, l);
            assert(pair_sum >= singles);
            empty = min(empty, max({add(t.f[u], 10), t.f[l], add(t.f[v], 10),
                                    half(add(t.f[pair_sum], 10))}));
        }
    };
    for (const auto& t : rows[W]) if (t.tag != "w") inspect(t, 0);
    for (const auto& t : rows[P]) inspect(t, 1);
    for (auto [x, y, z] : actions) {
        for (const auto& a : rows[x]) for (const auto& b : rows[y]) {
            auto t = product(a, b, z);
            if (final_black(z)) {
                inspect(t, 2);
                assert(covered(rows[Z], child(t)));
                ++checks;
            }
            if (z != Z) {
                assert(covered(rows[z], t));
                ++checks;
            }
        }
    }
    cout << "checks " << checks << endl;
    for (int j = 0; j < 3; ++j) {
        cout << "margins " << j;
        for (int v : low[j]) cout << ' ' << v;
        cout << endl;
    }
    cout << "black empty " << empty << endl;
    constexpr array<array<int, 3>, 3> required{{{2, 6, 8}, {0, 4, 4}, {4, 8, 14}}};
    for (int j = 0; j < 3; ++j) for (int k = 0; k < 3; ++k)
        assert(low[j][k] >= required[j][k] && low[j][k] < 1000);
    assert(empty >= 4 && empty < 1000);
}
}

int main() {
    make_rules();
    make_tags();
    extra_tags();
    white = vertex(2, -8);
    black = vertex(7, 2);
    white.tag = "w";
    black.tag = "b";
    const auto rows = generate();
    cout << "tables";
    for (const auto& family : rows) cout << ' ' << family.size();
    cout << endl;
    verify(rows);
}
