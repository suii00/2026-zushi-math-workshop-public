// 第33巡 counts/check_middle.cpp の二十語と十六組の同期を用いる。
// 白黒間が森で各黒の白次数が二の場合。C++20、外部入力なし。
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <string>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error Assertions must be enabled.
#endif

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
    string tag;
    Table() { f.fill(missing); }

    bool covers(const Table& t) const {
        // 比較の向きは「自分の保証が弱い」。よく落ちる欄を先に検査する。
        if (tag != t.tag) return false;
        for (int i : {2, 4, 6, 12, 14, 24, 40, 8, 9, 15})
            if (f[i] > t.f[i]) return false;
        int fails = 0;
        for (int i = 0; i < slots; ++i) fails |= (f[i] > t.f[i]);
        return !fails;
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
            int limit = i < singles ? 18 : 36;
            r.f[i] = r.f[i] < -2 * limit ? missing : min(r.f[i], limit);
        }
    }
    return r;
}

Table vertex(int occupied, int vacant) {
    Table p;
    p.f[slot("")] = p.f[slot("DC")] = occupied;
    p.f[slot("D")] = p.f[slot("D*")] = vacant;
    return p;
}

int margin(const Table& p, int direction) {
    array<int, singles> cost{};
    int best = missing;
    for (int i = 0; i < singles; ++i) {
        for (char h : word[i / 2])
            cost[i] += 10 * ((h == 'C' || h == 'L') - (h == 'U') +
                              direction * ((h == 'U') - (h == 'D' || h == 'L')));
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


// 切替を使える十三点の木。左の根に右の子を一つ付けるたび括弧で囲む。
const string branch = "b(w(b(w)))";
const string arm = "w(b(w(b(w(" + branch + ")(" + branch + ")))))";
set<string> tags;

void make_tags() {
    // 各部分木で右端の子を何本か（零本も可）除いた全ての形。
    for (size_t i = 0; i < arm.size(); ++i) {
        if (arm[i] != 'w' && arm[i] != 'b') continue;
        int depth = 0;
        for (size_t j = i; j < arm.size(); ++j) {
            depth += (arm[j] == '(') - (arm[j] == ')');
            if (depth < 0) break;
            if (depth == 0) tags.insert(arm.substr(i, j - i + 1));
        }
    }
    assert(arm == "w(b(w(b(w(b(w(b(w))))(b(w(b(w))))))))");
    tags.erase(arm);
}

Table white, black;
enum Kind { W, B, Z, F, kinds };
using Families = array<Family, kinds>;
const array<array<Kind, 3>, 4> grammar{{
    {W, B, W}, {F, W, B}, {B, W, Z}, {F, Z, F}
}};

void drop_star(Table& p) {
    // 黒同士の辺でだけ接続する。親に渡す際、星の有無を区別しない。
    for (int i = 0; i < singles; i += 2) p.f[i + 1] = p.f[i];
    for (int i = singles; i < slots; ++i) {
        auto [u, v] = pairs[i - singles];
        for (int j = singles; j < slots; ++j) {
            auto [x, y] = pairs[j - singles];
            if (u / 2 == x / 2 && v / 2 == y / 2)
                p.f[i] = max(p.f[i], p.f[j]);
        }
    }
}

Table combine(const Table& a, const Table& b, Kind out) {
    Table c = b;
    if (out == F) drop_star(c);
    Table p = join(a, c);
    if (!a.tag.empty() && !b.tag.empty()) {
        string s = a.tag + "(" + b.tag + ")";
        if (s == arm) p.f[slot("DC")] = max(6, p.f[slot("DC")]);
        if (tags.contains(s)) p.tag = s;
    }
    return p;
}

Families generate() {
    Families family;
    family[W] = {white};
    family[F] = {black};
    Families fresh = family;
    for (int g = 0; g < 80; ++g) {
        Families next;
        bool found = false;
        for (auto [x, y, z] : grammar) {
            auto test = [&](const Table& a, const Table& b) {
                Table t = combine(a, b, z);
                if (!covered(family[z], t) && keep(next[z], t)) found = true;
            };
            for (const auto& a : fresh[x]) for (const auto& b : family[y]) test(a, b);
            for (const auto& b : fresh[y]) for (const auto& a : family[x]) test(a, b);
        }
        if (!found) return family;
        for (int i = 0; i < kinds; ++i)
            for (const auto& p : next[i]) keep(family[i], p);
        fresh = std::move(next);
    }
    return family;
}

void verify(const Families& family) {
    truncate_values = false;
    assert(covered(family[W], white) && covered(family[F], black));
    long long checks = 0;
    for (auto [x, y, z] : grammar) {
        for (const auto& a : family[x]) for (const auto& b : family[y]) {
            Table p = combine(a, b, z);
            assert(covered(family[z], p));
            ++checks;
        }
    }
    cout << "checks " << checks << '\n';
    for (int s : {0, 1, -1}) {
        cout << "margins " << s;
        for (auto z : {W, Z}) {
            int best = 1000;
            for (const auto& p : family[z]) {
                if (z == W && p.tag == "w") continue;
                best = min(best, margin(p, s));
            }
            if (z == W) assert(best >= (s == 0 ? 1 : s == 1 ? 6 : 8));
            if (z == Z) assert(best >= (s == 0 ? 4 : s == 1 ? 10 : 16));
            cout << ' ' << best;
        }
        cout << '\n';
    }
    int best = 1000;
    for (const auto& p : family[Z]) {
        int guarantee = max(p.f[slot("U*")], p.f[slot("UCU*")]);
        best = min(best, add(guarantee, 10));
    }
    assert(best >= 4);
    cout << "U* or UCU* " << best << endl;
}
}

int main() {
    make_rules();
    make_tags();
    white = vertex(2, -8);
    black = vertex(7, 2);
    white.tag = "w";
    black.tag = "b";
    cout << "rules " << rules.size() << ' ' << double_rules.size()
         << " tags " << tags.size() << endl;
    const auto family = generate();
    cout << "tables";
    for (const auto& f : family) cout << ' ' << f.size();
    cout << endl;
    verify(family);
}
