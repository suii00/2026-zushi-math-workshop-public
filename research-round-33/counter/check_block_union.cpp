// 問題13　ブロックグラフ上の二局の和集合。標準 C++20 のみ。
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error "Assertions are required to verify the closed families."
#endif

namespace {
using namespace std;
constexpr int W = 11, subsets = 1 << W;
constexpr int none = -100;
using Bits = uint16_t;
using Rule = array<int, 3>;
const array<string, W> words = {
    "", "D", "U", "DC", "DD", "DL", "DU", "UC", "UL", "DDC", "DUC"
};

set<string> expand(string w, size_t limit) {
    set<string> found;
    vector<string> stack{w};
    while (!stack.empty()) {
        string v = stack.back();
        stack.pop_back();
        if (!found.insert(v).second || v.size() + 2 > limit) continue;
        for (size_t i = 0; i <= v.size(); ++i) {
            auto insert = [&](bool full) {
                stack.push_back(v.substr(0, i) + (full ? "DC" : "CD") + v.substr(i));
            };
            insert(i == 0 || v[i - 1] == 'C');
            if (i < v.size()) insert(v[i] != 'C');
        }
    }
    return found;
}

bool jump(char a, char b) {
    return (a == 'C' && b == 'U') || (a == 'U' && b == 'C') ||
           (a == 'L' && b == 'D') || (a == 'D' && b == 'L');
}

// 右の語に合わせる左の文字位置を全部選ぶ。
set<Rule> joins() {
    set<Rule> out;
    for (int i = 0; i < W; ++i) for (int j = 0; j < W; ++j) {
        for (auto& a : expand(words[i], 7)) for (auto& b : expand(words[j], 4)) {
            for (unsigned m = 0; m < (1u << a.size()); ++m) {
                if (size_t(popcount(m)) != b.size()) continue;
                string c;
                size_t p = 0;
                for (size_t k = 0; k < a.size(); ++k) {
                    if (!(m & (1u << k))) {
                        c += a[k];
                        continue;
                    }
                    char s = a[k], t = b[p++];
                    if (s == 'D' && t == 'D') c += 'U';
                    else if (s == 'D' && t == 'C') c += 'L';
                    else if (!jump(s, t)) {
                        c = "?";
                        break;
                    }
                }
                auto it = find(words.begin(), words.end(), c);
                if (it != words.end()) out.insert({int(it - words.begin()), i, j});
            }
        }
    }
    return out;
}

// x の一穴、x,y の二穴の順。どちらも左の根 x を初めに空ける。
using Opening = set<pair<int, int>>;
Opening opening(bool both) {
    Opening op;
    for (int i = 0; i < W; ++i) for (int j = 0; j < W; ++j) {
        for (auto& a : expand(words[i], 6)) for (auto& b : expand(words[j], 6)) {
            if (a.empty() || a.front() != 'D') continue;
            if (both && (b.empty() || b.front() != 'D')) continue;
            if (a.size() - 1 != b.size() - both) continue;
            if (equal(a.begin() + 1, a.end(), b.begin() + both, jump))
                op.emplace(i, j);
        }
    }
    return op;
}

struct Matrix {
    vector<Rule> rules;
    // 第2局で、二集合のどれかの語の組から得る出力語の集合。
    Bits reach[subsets][subsets]{};

    void init(const set<Rule>& triples) {
        rules.assign(triples.begin(), triples.end());
        for (auto [a, i, j] : rules) reach[1 << i][1 << j] |= 1 << a;
        for (int x = 1; x < subsets; ++x) for (int y = 1; y < subsets; ++y) {
            int u = x & -x, v = y & -y;
            if (x != u) reach[x][y] = reach[u][y] | reach[x - u][y];
            else if (y != v) reach[x][y] = reach[x][v] | reach[x][y - v];
        }
    }
};

Matrix fixed_root, either_root;
array<vector<Rule>, W> triples;
vector<Rule> triple_opening(const Opening& op) {
    set<Rule> result;
    for (auto [x, y] : op) for (auto [a, i, j] : fixed_root.rules) {
        if (x == a) result.insert({i, y, j});
        if (y == a) result.insert({x, i, j});
    }
    return {result.begin(), result.end()};
}

void setup() {
    auto fixed = joins(), both = fixed;
    for (auto [a, i, j] : fixed) both.insert({a, j, i});
    fixed_root.init(fixed);
    either_root.init(both);
    array<set<Rule>, W> rules;
    // 三者のうち最初の根を残す。木の形と結合順を二局別々に選べる。
    for (auto [a, i, j] : fixed) for (auto [b, k, l] : fixed) {
        if (j == b) {
            rules[a].insert({i, k, l});
            rules[a].insert({i, l, k});
        }
        if (i == b) {
            rules[a].insert({k, l, j});
            rules[a].insert({k, j, l});
        }
    }
    size_t total = 0;
    for (int a = 0; a < W; ++a) {
        triples[a].assign(rules[a].begin(), rules[a].end());
        total += triples[a].size();
    }
    cout << "rules " << fixed.size() << ' ' << both.size() << ' ' << total << '\n';
}

struct Block {
    // 第1局の語を i に固定。v[i][q] は得点 q-1 以上の第2局の語の集合。
    array<array<Bits, 3>, W> v{};
    int at(int i, int j) const {
        for (int q = 2; q >= 0; --q) if (v[i][q] & (1 << j)) return q - 1;
        return none;
    }
    void raise(int i, int j, int score) {
        for (int q = 0; q <= 2 && q - 1 <= score; ++q) v[i][q] |= 1 << j;
    }
    void merge(const Block& b) {
        for (int i = 0; i < W; ++i) for (int q = 0; q <= 2; ++q) v[i][q] |= b.v[i][q];
    }
    bool below(const Block& b) const {
        for (int i = 0; i < W; ++i) for (int q = 0; q <= 2; ++q)
            if (v[i][q] & ~b.v[i][q]) return false;
        return true;
    }
};

struct Table {
    int e = 0;
    array<Block, 4> row;
    bool below(const Table& b) const {
        return e == b.e && row[3].below(b.row[3]) && row[1].below(b.row[1])
            && row[2].below(b.row[2]) && row[0].below(b.row[0]);
    }
    bool covered(const vector<Table>& bank) const {
        return any_of(bank.begin(), bank.end(), [&](const Table& t) { return t.below(*this); });
    }
};

Table base() {
    Table t;
    t.e = 1;
    for (int i : {0, 1}) for (int j : {0, 1}) {
        int occ = (1 - i) + 2 * (1 - j);
        for (int k = 0; k < 4; ++k)
            if ((occ & k) == occ) t.row[k].raise(i, j, occ ? 0 : -1);
    }
    return t;
}

// 二表の下界の和に bonus を足す。第1局は規則を走査し第2局は集合演算を使う。
void product(Block& out, const Block& x, const Block& y, int bonus, const Matrix& m) {
    for (auto [a, i, j] : m.rules) {
        auto& r = x.v[i];
        auto& s = y.v[j];
        if (!r[0] || !s[0]) continue;
        auto& t = out.v[a];
        if (bonus) t[0] |= m.reach[r[0]][s[0]];
        t[bonus] |= m.reach[r[0]][s[1]] | m.reach[r[1]][s[0]];
        t[bonus + 1] |= m.reach[r[0]][s[2]] | m.reach[r[1]][s[1]] | m.reach[r[2]][s[0]];
        if (!bonus) t[2] |= m.reach[r[1]][s[2]] | m.reach[r[2]][s[1]];
    }
}

// 一点を残す、クリーク全体を残す、クリーク全体を残しつつ左の根を指定する。
enum class Join { vertex, clique, anchored };
Table combine(const Table& x, const Table& y, Join mode) {
    bool one = mode == Join::vertex;
    const Matrix& m = mode == Join::clique ? either_root : fixed_root;
    Table t;
    t.e = one ? x.e * (1 - y.e) : (x.e || y.e);
    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
        if (one ? i + j != 3 : (i & j) != 0) continue;
        product(t.row[one ? i : i + j], x.row[i], y.row[j], x.e * y.e, m);
    }
    t.row[1].merge(t.row[0]);
    t.row[2].merge(t.row[0]);
    t.row[3].merge(t.row[1]);
    t.row[3].merge(t.row[2]);
    return t;
}

// 三者を同時に結合。初めから一欄を選んでおき、途中で得点を丸めない。
int best3(const Table& x, const Table& y, const Table& z, int p, int q,
          const vector<Rule>& first, const vector<Rule>& second) {
    const int bonus = max(0, x.e + y.e + z.e - 1);
    int best = none;
    for (auto [i, j, k] : first) for (auto [a, b, c] : second) {
        int u = x.row[p].at(i, a);
        if (u == none) continue;
        int v = y.row[q].at(j, b);
        if (v == none) continue;
        int w = z.row[3 - p - q].at(k, c);
        if (w == none) continue;
        best = max(best, u + v + w + bonus);
        if (best >= 1) return best;
    }
    return best;
}

void reinforce(Table& out, const Table& x, const Table& y, const Table& z) {
    assert(out.e == x.e * (1 - y.e) * (1 - z.e));
    for (int p = 0; p < 4; ++p) for (int q = 0; q < 4; ++q) if (!(p & q))
        for (int i = 0; i < W; ++i) for (int j = 0; j < W; ++j) {
            int v = best3(x, y, z, p, q, triples[i], triples[j]);
            for (int k = 0; k < 4; ++k) if ((k & p) == p) out.row[k].raise(i, j, v);
        }
}

bool retain(vector<Table>& bank, const Table& t) {
    if (t.covered(bank)) return false;
    erase_if(bank, [&](const Table& a) { return t.below(a); });
    bank.push_back(t);
    return true;
}

// F は一点の根、R はクリークを境界に残した表。
struct Families {
    vector<Table> f{base()}, r;
    int rounds = 0;
    void generate() {
        for (;;) {
            auto old = f;
            bool change = false;
            for (auto& x : old) for (auto& y : old)
                change |= retain(f, combine(x, y, Join::vertex));
            if (!change) break;
        }
        for (;;) {
            ++rounds;
            auto old = f;
            for (auto& x : old) retain(r, x);
            for (;;) {
                auto prev = r;
                bool change = false;
                for (auto& y : old) for (auto& z : prev)
                    change |= retain(r, combine(y, z, Join::clique));
                if (!change) break;
            }
            bool change = false;
            for (auto& x : old) for (auto& y : old)
                change |= retain(f, combine(x, y, Join::vertex));
            for (auto& y : old) for (auto& z : r) {
                auto group = combine(y, z, Join::clique);
                for (auto& x : old) {
                    auto t = combine(x, group, Join::vertex);
                    if (!t.covered(f)) {
                        reinforce(t, x, y, z);
                        change |= retain(f, t);
                    }
                }
            }
            if (!change) break;
        }
        cout << "families " << rounds << ' ' << f.size() << ' ' << r.size() << '\n';
    }

    void check() const {
        assert(base().covered(f));
        int two = 0, group = 0, three = 0, extra = 0;
        for (auto& x : f) {
            assert(x.covered(r));
            for (auto& y : f) {
                assert(combine(x, y, Join::vertex).covered(f));
                ++two;
            }
        }
        for (auto& y : f) for (auto& z : r) {
            auto g = combine(y, z, Join::clique);
            assert(g.covered(r));
            ++group;
            for (auto& x : f) {
                auto t = combine(x, g, Join::vertex);
                if (!t.covered(f)) {
                    ++extra;
                    reinforce(t, x, y, z);
                    assert(t.covered(f));
                }
                ++three;
            }
        }
        cout << "closed " << two << ' ' << group << ' ' << three << ' ' << extra << '\n';
    }
};

bool good(const Table& x, const Table& y, const Opening& one, const Opening& two, int bound) {
    for (auto [i, j] : one) for (auto [s, t] : two) for (int k = 0; k < 4; ++k) {
        int a = x.row[k].at(i, s), b = y.row[3 - k].at(j, t);
        if (a != none && b != none && a + b + x.e * y.e >= bound) return true;
    }
    return false;
}

void verify_edges(const Families& data, bool same) {
    auto one = opening(same), two = opening(true);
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
