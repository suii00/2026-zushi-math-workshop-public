// 根で同期する規則を生成し、全ての部分の組立てと根位置について包含を再検査する。
// C++20。入力、外部プログラム、ファイルの読み書きは不要。
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace {
using namespace std;

const array<string, 20> word{
    "", "D", "U", "DC", "DD", "DL", "DU", "UC", "UD", "UL",
    "DLC", "UCC", "UCD", "UCL", "UCU", "UCUC", "DDD", "DUC", "DLL", "DLD"
};

// 各語に根不問、根空の二欄。星は根空。
const array<pair<string, string>, 16> sums{{
    {"D", "U"}, {"D", "U*"}, {"D", "UC"}, {"D", "UCU*"}, {"D", "DUC"},
    {"D*", "U*"}, {"D*", "UC*"}, {"D*", "UCU*"}, {"D*", "DUC*"},
    {"U*", "DD"}, {"U*", "DD*"}, {"U*", "DL"}, {"U*", "DL*"},
    {"U*", "DU*"}, {"U*", "UD*"}, {"U*", "UL*"}
}};
constexpr int singles = 2 * int(word.size());
constexpr int slots = singles + int(sums.size());
constexpr int missing = -1000000;
array<pair<int, int>, sums.size()> pairs;
vector<array<int, 3>> rules;
vector<array<int, 7>> double_rules;

int slot(string s) {
    bool empty = s.ends_with('*');
    if (empty) s.pop_back();
    auto it = find(word.begin(), word.end(), s);
    assert(it != word.end());
    return 2 * int(it - word.begin()) + empty;
}

int pair_slot(int a, int b) {
    if (a > b) swap(a, b);
    auto it = find(pairs.begin(), pairs.end(), pair(a, b));
    return it == pairs.end() ? -1 : singles + int(it - pairs.begin());
}

void expand(const string& s, size_t limit, set<string>& result) {
    if (!result.insert(s).second || s.size() + 2 > limit) return;
    for (size_t i = 0; i <= s.size(); ++i) {
        auto insert_pair = [&](bool occupied) {
            expand(s.substr(0, i) + (occupied ? "DC" : "CD") + s.substr(i), limit, result);
        };
        insert_pair(i == 0 || s[i - 1] == 'C');
        if (i < s.size()) insert_pair(s[i] != 'C');
    }
}

// 右側の全ての文字を左側の文字と組にする。添字の順を保つ。
void synchronize(const string& a, const string& b, size_t i, size_t j,
                 const string& out, set<int>& outputs) {
    if (a.size() - i < b.size() - j || out.size() > 4) return;
    if (i == a.size()) {
        auto it = find(word.begin(), word.end(), out);
        if (it != word.end()) outputs.insert(2 * int(it - word.begin()));
        return;
    }
    synchronize(a, b, i + 1, j, out + a[i], outputs);
    if (j == b.size()) return;
    string p{a[i], b[j]};
    if (p == "CU" || p == "DL" || p == "LD" || p == "UC")
        synchronize(a, b, i + 1, j + 1, out, outputs);
    if (p == "DD") synchronize(a, b, i + 1, j + 1, out + 'U', outputs);
    if (p == "DC") synchronize(a, b, i + 1, j + 1, out + 'L', outputs);
}

void make_rules() {
    for (size_t i = 0; i < sums.size(); ++i) {
        pairs[i] = {slot(sums[i].first), slot(sums[i].second)};
        assert(pairs[i].first < pairs[i].second);
    }
    array<set<string>, word.size()> left, right;
    for (size_t i = 0; i < word.size(); ++i) {
        expand(word[i], 8, left[i]);
        expand(word[i], 5, right[i]);
    }
    for (int i = 0; i < singles; i += 2) {
        for (int j = 0; j < singles; j += 2) {
            set<int> outputs;
            for (const auto& a : left[i / 2])
                for (const auto& b : right[j / 2])
                    synchronize(a, b, 0, 0, "", outputs);
            for (int k : outputs) {
                rules.push_back({i + 1, j, k + 1});
                rules.push_back({i, j + 1, k});
            }
        }
    }
    array<vector<pair<int, int>>, singles> producing;
    for (auto [i, j, k] : rules) {
        producing[k].push_back({i, j});
        if (k % 2) producing[k - 1].push_back({i, j});
    }
    set<array<int, 7>> both;
    for (int k = 0; k < slots; ++k) {
        auto [u, v] = k < singles ? pair(k, k) : pairs[k - singles];
        for (auto [i, j] : producing[u]) {
            for (auto [p, q] : producing[v]) {
                int s = pair_slot(i, p), t = pair_slot(j, q);
                if (s >= 0 || t >= 0)
                    both.insert({min(i, p), max(i, p), s, min(j, q), max(j, q), t, k});
            }
        }
    }
    double_rules.assign(both.begin(), both.end());
}

int add(int a, int b) {
    if (a == missing || b == missing) return missing;
    return a + b;
}

int half(int a) {
    if (a == missing) return missing;
    return a / 2 + int(a > 0 && a % 2);
}

struct Table {
    array<int, slots> f;
    Table() { f.fill(missing); }

    bool covers(const Table& t) const {
        for (int i = 0; i < slots; ++i)
            if (f[i] > t.f[i]) return false;
        return true;
    }
};

using Family = vector<Table>;

// 探索の間だけ値を切り下げる。検証ではこの処理を使わない。
bool truncate_values = true;

Table join(const Table& a, const Table& b) {
    Table r;
    for (auto [i, j, k] : rules)
        r.f[k] = max(r.f[k], add(a.f[i], b.f[j]));
    for (auto [i, j, s, u, v, t, k] : double_rules) {
        int x = s < 0 ? add(a.f[i], a.f[j]) : a.f[s];
        int y = t < 0 ? add(b.f[u], b.f[v]) : b.f[t];
        int z = add(x, y);
        if (k < singles) z = half(z);
        r.f[k] = max(r.f[k], z);
    }
    for (int i = 0; i < singles; i += 2)
        r.f[i] = max(r.f[i], r.f[i + 1]);
    for (int i = singles; i < slots; ++i) {
        auto [u, v] = pairs[i - singles];
        r.f[i] = max(r.f[i], add(r.f[u], r.f[v]));
    }
    if (truncate_values) {
        for (int i = 0; i < slots; ++i) {
            int limit = i < singles ? 36 : 72;
            r.f[i] = r.f[i] < -2 * limit ? missing : min(r.f[i], limit);
        }
    }
    return r;
}

// 根が占有なら指定量を引く。空を強制するときはその欄だけ使う。
Table reserve(const Table& p, bool force_empty = false, int amount = 20) {
    Table q;
    for (int i = 0; i < singles; i += 2) {
        q.f[i] = q.f[i + 1] = p.f[i + 1];
        if (!force_empty) q.f[i] = max(q.f[i], add(p.f[i], -amount));
    }
    for (int i = singles; i < slots; ++i) {
        auto [u, v] = pairs[i - singles];
        int value = add(q.f[u], q.f[v]);
        int k = pair_slot(u | 1, v | 1);
        if (k >= 0) value = max(value, p.f[k]);
        if (!force_empty)
            value = max(value, add(p.f[i], -amount * ((u % 2 == 0) + (v % 2 == 0))));
        q.f[i] = value;
    }
    return q;
}

Table shift(Table p, int amount) {
    for (int i = 0; i < slots; ++i)
        p.f[i] = add(p.f[i], amount * (i < singles ? 1 : 2));
    return p;
}

Table vertex(int occupied, int vacant) {
    Table p;
    p.f[slot("")] = p.f[slot("DC")] = occupied;
    p.f[slot("D")] = p.f[slot("D*")] = vacant;
    return p;
}

const Table c = vertex(24, 4), m = vertex(4, -16), b = vertex(4, 4);
const Table short_arm = shift(m, -3);

Table long_two() { return shift(join(m, b), 3); }

Table long_three() {
    Table first = reserve(join(c, join(m, b)));
    Table second = join(c, join(m, reserve(b, true)));
    for (int i = 0; i < slots; ++i)
        first.f[i] = max(first.f[i], second.f[i]);
    return shift(first, 3);
}

int margin(const Table& p) {
    array<int, singles> cost{};
    int best = missing;
    for (int i = 0; i < singles; ++i) {
        for (char h : word[i / 2])
            cost[i] += 20 * ((h == 'C' || h == 'L') - (h == 'U'));
        best = max(best, add(p.f[i], -cost[i]));
    }
    for (int i = singles; i < slots; ++i) {
        auto [u, v] = pairs[i - singles];
        best = max(best, half(add(p.f[i], -cost[u] - cost[v])));
    }
    return best;
}

bool covered(const Family& family, const Table& p) {
    return any_of(family.begin(), family.end(), [&](const auto& q) { return q.covers(p); });
}

bool keep(Family& family, const Table& p) {
    if (covered(family, p)) return false;
    erase_if(family, [&](const auto& q) { return p.covers(q); });
    family.push_back(p);
    return true;
}

Family unite(Family a, const Family& b) {
    for (const auto& p : b) keep(a, p);
    return a;
}

Family prefix(const Table& root, const Family& right) {
    Family result;
    for (const auto& p : right) keep(result, join(root, p));
    return result;
}

void attach(Family& family, const Family& children) {
    for (;;) {
        bool changed = false;
        Family old = family;
        for (const auto& p : old)
            for (const auto& q : children)
                changed |= keep(family, join(p, q));
        if (!changed) return;
    }
}

struct Certificate {
    Family stars, pending, two, E, F, X, Y;
};

Table stem_x(const Table& p) { return join(m, join(c, join(m, p))); }
Table stem_y(const Table& p) { return join(c, join(m, join(c, p))); }

Certificate generate() {
    Certificate d;
    d.stars = {c};
    attach(d.stars, {short_arm});
    d.Y = {long_three()};
    for (;;) {
        d.pending = d.stars;
        attach(d.pending, unite(d.X, d.Y));
        d.two.clear();
        for (const auto& p : d.pending) keep(d.two, join(p, long_two()));
        attach(d.two, {long_two()});
        d.E = d.pending;
        for (const auto& p : d.two) keep(d.E, reserve(p));
        d.F = {m};
        attach(d.F, d.Y);
        bool changed = false;
        for (const auto& p : d.E) {
            changed |= keep(d.X, stem_x(p));
            changed |= keep(d.Y, stem_y(p));
        }
        for (const auto& p : d.F) changed |= keep(d.Y, stem_y(p));
        for (const auto& p : d.Y) changed |= keep(d.X, join(m, p));
        for (const auto& p : d.X) changed |= keep(d.Y, join(c, p));
        if (!changed) return d;
    }
}

// 以下では候補の生成順に頼らず、全規則の入力の直積を検査する。
int inclusions = 0;

void expect(const Family& family, const Table& p) {
    assert(covered(family, p));
    ++inclusions;
}

void verify(const Certificate& d) {
    assert(!truncate_values);
    expect(d.stars, c);
    expect(d.Y, long_three());
    expect(d.F, m);
    for (const auto& p : d.stars) {
        expect(d.stars, join(p, short_arm));
        expect(d.pending, p);
    }
    for (const auto& p : d.pending) {
        expect(d.E, p);
        expect(d.two, join(p, long_two()));
        for (const auto& q : d.X) expect(d.pending, join(p, q));
        for (const auto& q : d.Y) expect(d.pending, join(p, q));
    }
    for (const auto& p : d.two) {
        expect(d.two, join(p, long_two()));
        expect(d.E, reserve(p));
    }
    for (const auto& p : d.F) {
        for (const auto& q : d.Y) expect(d.F, join(p, q));
        expect(d.Y, stem_y(p));
    }
    for (const auto& p : d.E) {
        expect(d.X, stem_x(p));
        expect(d.Y, stem_y(p));
    }
    for (const auto& p : d.X) expect(d.Y, join(c, p));
    for (const auto& p : d.Y) expect(d.X, join(m, p));
}

void roots(const Certificate& d) {
    int minimum = 1000;
    size_t core = 0, path = 0;
    auto test = [&](const Table& p) {
        int value = margin(p);
        assert(value > 0);
        minimum = min(minimum, value);
    };
    for (const auto& p : d.E) { test(p); ++core; }
    for (const auto& p : d.F) { test(p); ++core; }
    // 根に接する側を色と長さの下限でまとめる。
    auto m2 = prefix(m, d.E), c2 = prefix(c, unite(d.E, d.F));
    auto m3 = unite(prefix(m, c2), d.X), c3 = unite(prefix(c, m2), d.Y);
    m2 = unite(m2, m3);
    c2 = unite(c2, c3);
    auto c1 = unite(c2, d.E), m1 = unite(m2, d.F);
    auto test_pairs = [&](const Table& root, const Family& left, const Family& right) {
        for (const auto& p : left) {
            Table first = join(root, p);
            for (const auto& q : right) {
                test(join(first, q));
                ++path;
            }
        }
    };
    test_pairs(m, c1, c3);
    test_pairs(m, c2, c2);
    test_pairs(c, unite(c1, m1), unite(c3, m3));
    auto both = unite(c2, m2);
    test_pairs(c, both, both);
    cout << "root " << core << " " << path << " minimum " << minimum << '\n';
}

// 全辺が長さ三の場合。大文字の E, F は元点が c, m_0 のときの表。
void three() {
    truncate_values = true;
    const Table mark = vertex(0, -16), end = vertex(8, 4);
    const Table stub = join(m, end);
    Family E, F, X, Y;
    for (;;) {
        E = {b};
        attach(E, X);
        attach(E, {stub});
        F = {mark};
        attach(F, Y);
        bool changed = false;
        for (const auto& p : E) {
            changed |= keep(X, join(m, join(c, p)));
            changed |= keep(Y, join(c, join(m, p)));
        }
        for (const auto& p : F) changed |= keep(X, join(m, join(c, p)));
        if (!changed) break;
    }
    Family plain = {b};
    attach(plain, X);
    truncate_values = false;
    inclusions = 0;
    int minimum = 1000;
    size_t count = 0;
    auto test = [&](const Table& p) {
        int value = margin(p);
        assert(value > 0);
        ++count;
        minimum = min(minimum, value);
    };
    expect(plain, b);
    for (const auto& p : plain) {
        expect(E, p);
        for (const auto& q : X) expect(plain, join(p, q));
    }
    expect(F, mark);
    for (const auto& p : E) {
        expect(E, join(p, join(m, end)));
        expect(X, join(m, join(c, p)));
        expect(Y, join(c, join(m, p)));
        test(p);
    }
    for (const auto& p : F) {
        expect(X, join(m, join(c, p)));
        for (const auto& q : Y) {
            expect(F, join(p, q));
            test(join(p, q));
        }
    }
    for (const auto& p : E)
        for (const auto& q : unite(E, F)) {
            test(join(join(m, p), join(c, q)));
            test(join(join(c, q), join(m, p)));
        }
    cout << "three " << plain.size() << " " << E.size() << " " << F.size() << " "
         << X.size() << " " << Y.size() << " " << inclusions << " "
         << count << " minimum " << minimum << '\n';
}
#include "check_overlay.hpp"
#include "check_mixed.hpp"
}  // namespace

int main(int argc, char** argv) {
    make_rules();
    cout << "rules " << rules.size() << " " << double_rules.size() << '\n';
    if (argc == 2 && string(argv[1]) == "--overlay") {
        overlay();
        return 0;
    }
    if (argc == 2 && string(argv[1]) == "--mixed") {
        mixed();
        return 0;
    }
    assert(argc == 1);
    Certificate d = generate();
    cout << "families " << d.stars.size() << " " << d.pending.size() << " "
         << d.two.size() << " " << d.E.size() << " " << d.F.size() << " "
         << d.X.size() << " " << d.Y.size() << '\n';
    truncate_values = false;
    verify(d);
    cout << "inclusions " << inclusions << '\n';
    roots(d);
    three();
}
