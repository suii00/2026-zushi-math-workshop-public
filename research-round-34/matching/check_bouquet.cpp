// 白根に偶閉路を付けるときに使う四語と三組の保証。
// C++20、外部入力なし。前稿の有限表の閉性も再検査する。
#define LEAF_TABLES_ONLY
#include "check_leaf.cpp"

namespace {
// 成分ごと、長短二弧の残し方ごとに全ての表で保証できる最小値。
int second(const Table& p) {
    static const int u = slot("U*"), l = slot("DL"), ul = pair_slot(u, l);
    assert(ul >= singles);
    return max({add(p.f[u], 25), add(p.f[l], 30), half(add(p.f[ul], 55))});
}

array<int, 2> guarantees(const Family& tables) {
    const int d = slot("D"), u = slot("U*"), b = slot("UL");
    const int du = pair_slot(d, u), ub = pair_slot(u, slot("UL*"));
    assert(du >= singles && ub >= singles);
    array<int, 2> low{1000, 1000};
    for (const auto& p : tables) {
        if (p.tag == "w") continue;
        const auto& q = p.f;
        int a = max({add(q[d], 30), add(q[u], 20), add(q[b], 15),
                     half(add(q[du], 50)), half(add(q[ub], 35))});
        low[0] = min(low[0], a);
        low[1] = min(low[1], second(p));
    }
    return low;
}
}

int main() {
    make_rules();
    make_tags();
    white = vertex(2, -8);
    black = vertex(7, 2);
    white.tag = "w";
    black.tag = "b";
    const auto rows = generate();
    verify(rows);
    for (int type : {int(W), P}) {
        auto m = guarantees(rows[type]);
        cout << (type == W ? 'W' : 'P') << ' ' << rows[type].size();
        for (int v : m) cout << ' ' << v;
        cout << endl;
        array<int, 2> claim = type == W ? array{18, 20} : array{22, 19};
        for (int j = 0; j < 2; ++j) assert(m[j] >= claim[j] && m[j] < 1000);
    }
    // 白根に二枝以上あるときは、黒い葉に向かう最後の一枝を付け直す。
    assert(!truncate_values);
    int low = 1000, checks = 0;
    for (const auto& a : rows[W]) if (a.tag != "w")
        for (int z : {int(F), M}) for (const auto& b : rows[z]) {
            low = min(low, second(join(a, b)));
            ++checks;
        }
    cout << "P internal " << checks << ' ' << low << endl;
    assert(low >= 24 && low < 1000);
}
