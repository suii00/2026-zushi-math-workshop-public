// 白黒間の木で、白次数三以上の黒点が一本の道上にある場合。
// C++20、外部入力なし。局所手順は check_route.py で検査する。
#include <map>
#include "forest_tables.hpp"

namespace {
constexpr int P = kinds, M = P + 1, H = M + 1, J = H + 1;
constexpr int X = J + 1, Y = X + 1, total = Y + 1;
constexpr array<array<int, 3>, 15> actions{{
    {W, B, W}, {F, W, B}, {B, W, H}, {H, W, H},
    {W, H, P}, {W, M, P}, {F, P, M}, {M, W, H},
    {P, H, X}, {P, M, X}, {M, P, J}, {J, W, J},
    {W, J, X}, {F, X, Y}, {W, Y, X}
}};

string stem(int n, string s = "w") {
    for (int i = 0; i < n; ++i)
        s = (s[0] == 'w' ? "b(" : "w(") + s + ")";
    return s;
}

const string seven = stem(6), nine = stem(8);
map<string, vector<pair<int, int>>> scores;

void local(int a, int b, int c, const string& op, int value) {
    assert(a >= 0 && b > 0 && c > 0 && a % 2 == b % 2 && b % 2 == c % 2);
    string fork = (a % 2 ? "b(" : "w(") + stem(b - 1) + ")(" + stem(c - 1) + ")";
    string shape = stem(a, fork);
    int j = slot(op);
    scores[shape].push_back({j, value});
    if (j % 2) scores[shape].push_back({j - 1, value});
}

void extra_tags() {
    local(2, 2, 2, "D", 4);
    local(2, 4, 4, "U", 2);
    local(2, 6, 6, "D", 0);
    local(3, 5, 5, "U", -2);
    local(3, 5, 5, "DC", 8);
    local(4, 4, 4, "D", 6);
    local(4, 4, 4, "DC", 6);
    local(6, 4, 4, "D", 10);
    local(6, 2, 4, "UC*", -4);
    local(6, 4, 2, "UC*", -4);
    scores[nine];  // 道の印も含める。
    for (const auto& item : scores) {
        const string& tree = item.first;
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
    assert(tags.contains(seven) && tags.contains(nine) && scores.contains(arm));
}

struct Row {
    Table t;
    // 3, 2, 1 は長さ三の道のうち、左から付ける点の残りの個数。
    int stage = 0, value = missing;

    bool covers(const Row& p) const {
        return (!stage || (stage == p.stage && value <= p.value)) && t.covers(p.t);
    }
};

using Sets = array<vector<Row>, total>;

Row product(const Row& a, const Row& b, int z) {
    Row r{combine(a.t, b.t, W)};
    if (auto it = scores.find(r.t.tag); it != scores.end())
        for (auto [j, v] : it->second) r.t.f[j] = max(r.t.f[j], v);
    static const int u = slot("U*"), d = slot("D");
    if (z == H && (b.t.tag == seven || b.t.tag == nine) && a.t.f[u] != missing) {
        r.stage = 3;
        r.value = a.t.f[u] - (b.t.tag == nine ? 6 : 0);
    } else if (b.stage && a.t.tag == (b.stage % 2 ? "w" : "b")) {
        if (b.stage == 1)
            r.t.f[d] = max(r.t.f[d], b.value);
        else {
            r.stage = b.stage - 1;
            r.value = b.value;
        }
    }
    return r;
}
}

#ifndef ROUTE_LOCAL_ONLY
namespace {
Sets generate() {
    Sets rows;
    rows[W] = {Row{white}};
    rows[F] = {Row{black}};
    Sets fresh = rows;
    for (int round = 0; round < 160; ++round) {
        Sets next;
        bool changed = false;
        for (auto [x, y, z] : actions) {
            auto insert = [&](const Row& a, const Row& b) {
                auto p = product(a, b, z);
                if (!covered(rows[z], p) && keep(next[z], p)) changed = true;
            };
            for (const auto& a : fresh[x]) for (const auto& b : rows[y]) insert(a, b);
            for (const auto& a : rows[x]) for (const auto& b : fresh[y]) insert(a, b);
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
    assert(covered(rows[W], Row{white}) && covered(rows[F], Row{black}));
    long long checks = 0;
    array<array<int, 3>, 4> low;
    for (auto& a : low) a.fill(1000);
    int empty = 1000;
    auto inspect = [&](const Table& t, int type) {
        for (int j = 0; j < 3; ++j)
            low[type][j] = min(low[type][j], margin(t, array{0, 1, -1}[j]));
        if (type == 3) {
            static const int u = slot("U*"), l = slot("UL*"), v = slot("UCU*");
            static const int both = pair_slot(u, l);
            assert(both >= singles);
            empty = min(empty, max({add(t.f[u], 10), t.f[l], add(t.f[v], 10),
                                    half(add(t.f[both], 10))}));
        }
    };
    for (auto [x, y, z] : actions)
        for (const auto& a : rows[x]) for (const auto& b : rows[y]) {
            assert(covered(rows[z], product(a, b, z)));
            ++checks;
        }
    for (const auto& p : rows[W]) if (p.t.tag != "w") inspect(p.t, 0);
    for (const auto& p : rows[P]) inspect(p.t, 1);
    for (const auto& p : rows[X]) inspect(p.t, 2);
    for (const auto& p : rows[H]) inspect(p.t, 3);
    for (const auto& p : rows[J]) inspect(p.t, 3);
    for (const auto& a : rows[B]) for (const auto& b : rows[X]) {
        inspect(product(a, b, Z).t, 3);
        ++checks;
    }
    cout << "checks " << checks << endl;
    constexpr array<array<int, 3>, 4> required{{{2, 6, 10}, {1, 6, 5}, {-1, 8, 5}, {4, 7, 16}}};
    for (int j = 0; j < 4; ++j) {
        cout << "margins " << j;
        for (int v : low[j]) cout << ' ' << v;
        cout << endl;
        for (int k = 0; k < 3; ++k)
            assert(low[j][k] >= required[j][k] && low[j][k] < 1000);
    }
    cout << "black empty " << empty << endl;
    assert(empty >= 2 && empty < 1000);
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
    for (int i : {int(W), int(B), P, M, H, J, X, Y}) cout << ' ' << rows[i].size();
    cout << endl;
    verify(rows);
}
#endif
