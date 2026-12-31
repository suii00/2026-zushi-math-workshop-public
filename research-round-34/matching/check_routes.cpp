// 白黒間の各木で、白い隣点が三つ以上ある黒点は同一道上。
// 候補生成と切り下げなしの閉包検査。C++20、外部入力なし。
#define ROUTE_LOCAL_ONLY
#include "check_route.cpp"

namespace {
using Action = array<int, 3>;

vector<Action> all_actions() {
    vector<Action> result{{F, Z, F}};
    result.insert(result.end(), actions.begin(), actions.end());
    result.push_back({B, X, Z});
    return result;
}

string split_at(int n, const string& a, const string& b) {
    assert(a[0] == 'w' && b[0] == 'w' && n % 2);
    return stem(n, "b(" + a + ")(" + b + ")");
}

const string five = stem(4);

void new_tags() {
    const string three = stem(2), ten = split_at(3, three, three);
    const string fifteen = split_at(3, split_at(1, three, three), three);
    for (const auto& a : {ten, fifteen})
        for (const auto& shape : {split_at(3, a, five), split_at(3, five, a)}) {
            scores[shape].push_back({slot("U"), -2});
            scores[shape].push_back({slot("DC"), 8});
        }
    scores[split_at(3, ten, ten)].push_back({slot("U"), -2});
    local(2, 4, 4, "D", 2);
    extra_tags();
}

Row extend(const Row& a, const Row& b, int z) {
    // 1～3 は前稿の長さ三の道、4～10 は新しい二本の枝。
    Row p = b.stage <= 3 ? product(a, b, z) : product(a, Row{b.t}, z);
    static const int u = slot("U*");
    if ((z == H || z == B) && b.t.tag == five && a.t.f[u] != missing) {
        p.stage = 10;
        p.value = a.t.f[u];
    } else if (z == J && a.stage == 4 && b.stage == 5) {
        p.stage = 3;
        p.value = a.value + b.value - 2;
    } else if (b.stage > 4 && a.t.tag == (b.stage % 2 ? "b" : "w")) {
        p.stage = b.stage - 1;
        p.value = b.value;
    } else if (z == B && (b.t.tag == seven || b.t.tag == nine) && a.t.f[u] != missing) {
        // 旧部分が黒同士の辺だけを子にもつ場合。
        p.stage = 3;
        p.value = a.t.f[u] - (b.t.tag == nine ? 6 : 0);
    }
    return p;
}

Row as_child(Row p) {
    drop_star(p.t);
    p.t.tag.clear();
    p.stage = 0;
    p.value = missing;
    return p;
}

bool complete(int z) { return z == H || z == J || z == Z; }

Sets candidates() {
    Sets f;
    f[W] = {Row{white}};
    f[F] = {Row{black}};
    Sets fresh = f;
    for (int round = 0; round < 160; ++round) {
        Sets next;
        bool changed = false;
        auto put = [&](int z, const Row& p) {
            if (!covered(f[z], p) && keep(next[z], p)) changed = true;
        };
        for (auto [x, y, z] : all_actions()) {
            auto test = [&](const Row& a, const Row& b) {
                Row p = extend(a, b, z);
                for (int i = 0; i < slots; ++i) {
                    int cap = i < singles ? 24 : 48;
                    int& v = p.t.f[i];
                    v = v < -2 * cap ? missing : min(v, cap);
                }
                if (complete(z)) put(Z, as_child(p));
                if (z != Z) put(z, p);
            };
            for (const auto& a : fresh[x]) for (const auto& b : f[y]) test(a, b);
            for (const auto& a : f[x]) for (const auto& b : fresh[y]) test(a, b);
        }
        if (!changed) break;
        for (int z = 0; z < total; ++z)
            for (const auto& p : next[z]) keep(f[z], p);
        fresh = std::move(next);
    }
    return f;
}

void verify_all(const Sets& rows) {
    assert(!truncate_values);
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
    for (const auto& p : rows[W]) if (p.t.tag != "w") inspect(p.t, 0);
    for (const auto& p : rows[P]) inspect(p.t, 1);
    for (const auto& p : rows[X]) inspect(p.t, 2);
    for (auto [x, y, z] : all_actions())
        for (const auto& a : rows[x]) for (const auto& b : rows[y]) {
            const Row p = extend(a, b, z);
            if (complete(z)) {
                inspect(p.t, 3);
                assert(covered(rows[Z], as_child(p)));
                ++checks;
            }
            if (z != Z) {
                assert(covered(rows[z], p));
                ++checks;
            }
        }
    cout << "checks " << checks << endl;
    constexpr array<array<int, 3>, 4> required{{{2, 6, 10}, {2, 6, 6}, {-1, 8, 6}, {4, 8, 16}}};
    for (int j = 0; j < 4; ++j) {
        cout << "margins " << j;
        for (int v : low[j]) cout << ' ' << v;
        cout << endl;
        for (int k = 0; k < 3; ++k)
            assert(low[j][k] >= required[j][k] && low[j][k] < 1000);
    }
    cout << "black empty " << empty << endl;
    assert(empty >= 3 && empty < 1000);
}
}

int main() {
    make_rules();
    make_tags();
    new_tags();
    white = vertex(2, -8);
    black = vertex(7, 2);
    white.tag = "w";
    black.tag = "b";
    truncate_values = false;
    const auto rows = candidates();
    cout << "tables";
    for (int i : {int(W), int(B), int(Z), int(F), P, M, H, J, X, Y})
        cout << ' ' << rows[i].size();
    cout << endl;
    verify_all(rows);
}
