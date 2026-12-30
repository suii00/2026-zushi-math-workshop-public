// 問題13　相異なる x,y を任意に指定する二局。標準 C++20 のみ。
#include <array>
#include <string>

namespace {
const std::array<std::string, 14> words = {
    "", "D", "U", "DC", "DD", "DL", "DU", "UC", "UL", "DDC", "DUC", "UCUC", "UCU", "UD"
};
}

#include "block_union.hpp"

namespace {
// 第2局に既に穴があると、他の外部操作なしに C や L を行えることがある。
const vector<string> marked_words = [] {
    vector<string> v(words.begin(), words.end());
    v.push_back("C");
    v.push_back("L");
    return v;
}();

Matrix start, advance_right, advance_left, choose_anchor;
void setup_marked() {
    assert(marked_words.size() == 16 && words[0].empty() && words[1] == "D" && words[7] == "UC");
    start.init(joins(words, words, marked_words, true));
    auto right = joins(words, marked_words, marked_words);
    auto left = joins(marked_words, words, marked_words);
    advance_right.init(right);
    advance_left.init(left);
    for (auto [a, i, j] : left) right.insert({a, j, i});
    choose_anchor.init(right);
    cout << "synchronization " << start.rules.size() << ' ' << advance_right.rules.size()
         << ' ' << advance_left.rules.size() << ' ' << choose_anchor.rules.size() << '\n';
}

// 三者の境界を完全に結ぶ。X は指定根、Y は第2局の穴を持つ側、Z は残り。
// initial なら Y の根を初めに空け、それ以外なら Y 内に穴が既にある。
void strengthen(Table& out, const Table& x, const Table& y, const Table& z, bool initial) {
    assert(out.e == x.e * (1 - y.e) * (1 - z.e));
    int bonus = max(0, x.e + y.e + z.e - 1);
    auto& add_y = initial ? start : advance_right;
    auto& group = initial ? start : choose_anchor;
    for (int p = 0; p < 4; ++p) for (int q = 0; q < 4; ++q) if (!(p & q)) {
        for (int a = 0; a < W; ++a) for (auto [i, j, k] : triples[a]) {
            auto& r = x.row[p].v[i];
            auto& s = y.row[q].v[j];
            auto& t = z.row[3 - p - q].v[k];
            if (!r[0] || !s[0] || !t[0]) continue;
            for (int u = 0; u < 3; ++u) if (r[u])
                for (int v = 0; v < 3; ++v) if (s[v])
                    for (int w = 0; w < 3; ++w) if (t[w]) {
                        // 得点は (u-1)+(v-1)+(w-1)+bonus。結合順を局別に選ぶ。
                        int level = min(2, u + v + w + bonus - 2);
                        if (level < 0) continue;
                        Bits joint = advance_right.lookup(r[u], group.lookup(t[w], s[v]))
                            | add_y.lookup(fixed_root.lookup(r[u], t[w]), s[v])
                            | advance_left.lookup(add_y.lookup(r[u], s[v]), t[w]);
                        for (int h = 0; h <= level; ++h) out.row[p].v[a][h] |= joint;
                    }
        }
    }
    out.row[1].merge(out.row[0]);
    out.row[2].merge(out.row[0]);
    out.row[3].merge(out.row[1]);
    out.row[3].merge(out.row[2]);
}

// 終端で Z を X 側か Y 側に付ける。第2局では Y に既に穴がある。
vector<Rule> marked_opening(const Opening& op) {
    set<Rule> result;
    for (auto [i, j] : op) {
        for (auto [a, u, v] : fixed_root.rules) if (a == i) result.insert({u, j, v});
        for (auto [a, u, v] : choose_anchor.rules) if (a == j) result.insert({i, v, u});
    }
    return {result.begin(), result.end()};
}

struct Marked {
    const Families& ordinary;
    vector<Table> bank;
    Opening one = opening(false, words), two = opening(false, marked_words);
    vector<Rule> first = triple_opening(one), second = marked_opening(two);

    explicit Marked(const Families& data) : ordinary(data) {}

    void extend(vector<Table> recent) {
        while (!recent.empty()) {
            vector<Table> next;
            for (auto& x : ordinary.f) for (auto& y : recent) {
                auto t = combine(x, y, Join::vertex, &advance_right);
                if (retain(bank, t)) next.push_back(t);
            }
            recent = std::move(next);
        }
    }

    // 初期の完全グラフと、中間・終端の完全グラフを同じ規則で処理する。
    // 生成時だけ不足する出力を追加し、検証時は全出力の被覆と終端を調べる。
    void cliques(bool initial, vector<Table>* extra) const {
        auto& right = initial ? ordinary.f : bank;
        auto& anchor = initial ? start : choose_anchor;
        size_t all = 0, shortcut = 0, direct = 0, repair = 0, end = 0;
        for (auto& z : ordinary.r) for (auto& y : right) {
            auto group = combine(z, y, Join::clique, &anchor);
            all += ordinary.f.size();
            // この群が既存の表で覆えれば、根は局ごとに選べ、橋の検証を適用できる。
            if (group.covered(bank)) {
                shortcut += ordinary.f.size();
                continue;
            }
            for (auto& x : ordinary.f) {
                if (!initial && !extra && !good(x, group, one, two, 0)) {
                    ++end;
                    bool ok = false;
                    for (int p = 0; p < 4; ++p) for (int q = 0; q < 4; ++q) if (!(p & q))
                        ok |= best3(x, y, z, p, q, first, second) >= 0;
                    assert(ok);
                }
                auto t = combine(x, group, Join::vertex, &advance_right);
                if (t.covered(bank)) continue;
                ++direct;
                strengthen(t, x, y, z, initial);
                if (t.covered(bank)) continue;
                if (initial && x.row[3].at(0, 0) != none && y.row[3].at(0, 0) != none
                    && z.e == 1 && z.row[3].at(1, 1) >= 1) {
                    // Nested.md の補修。X,Y は単点、第1局 UC、第2局は空語。
                    ++repair;
                    t.row[3].raise(7, 0, 0);
                }
                if (extra) {
                    if (!t.covered(bank)) retain(*extra, t);
                } else assert(t.covered(bank));
            }
        }
        if (!extra) cout << (initial ? "initial" : "interior") << ' ' << all << ' '
                         << shortcut << ' ' << direct << ' ' << repair << ' ' << end << '\n';
    }

    void generate() {
        for (auto& x : ordinary.f) for (auto& y : ordinary.f)
            retain(bank, combine(x, y, Join::vertex, &start));
        extend(bank);
        cout << "marked " << bank.size();
        for (;;) {
            vector<Table> extra, recent;
            cliques(true, &extra);
            cliques(false, &extra);
            for (auto& t : extra) if (retain(bank, t)) recent.push_back(t);
            if (recent.empty()) break;
            extend(std::move(recent));
            cout << ' ' << bank.size();
        }
        cout << '\n';
    }

    void check() const {
        size_t initial = 0, interior = 0;
        for (auto& x : ordinary.f) {
            for (auto& y : ordinary.f) {
                assert(combine(x, y, Join::vertex, &start).covered(bank));
                ++initial;
            }
            for (auto& y : bank) {
                assert(combine(x, y, Join::vertex, &advance_right).covered(bank));
                assert(good(x, y, one, two, 0));
                ++interior;
            }
        }
        cout << "bridges " << initial << ' ' << interior << '\n';
        cout << "endings " << one.size() << ' ' << two.size() << ' '
             << first.size() << ' ' << second.size() << '\n';
        cliques(true, nullptr);
        cliques(false, nullptr);
    }
};
}  // namespace

int main() {
    setup();
    setup_marked();
    Families data;
    data.generate();
    data.check();
    Marked marked(data);
    marked.generate();
    marked.check();
}
