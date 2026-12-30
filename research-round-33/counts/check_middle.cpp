// 一回細分で目標外の駒に半分の重みを置く。C++20、外部入力なし。
// 同期規則は第32巡 counter/check_subdivide.cpp の二十語と十六組。
// 生成後に切り捨てを外して全ての組立て規則を再検査する。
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


const Table white = vertex(2, -8);
const Table black = vertex(7, 2);
const Table vacant_black = vertex(missing, 2);

// 一般の白根 W と黒根 Z。白の子は Z、Z には W を一つ付ける。
struct Plain {
    Family W, Z;
};

Plain generate_plain() {
    Plain full{{white}, {}}, fresh = full;
    while (!fresh.W.empty() || !fresh.Z.empty()) {
        Plain next;
        auto collect = [](const Family& old, Family& f, const Table& p) {
            if (!covered(old, p)) keep(f, p);
        };
        for (const auto& w : fresh.W) {
            collect(full.Z, next.Z, join(black, w));
            for (const auto& z : full.Z)
                collect(full.W, next.W, join(w, z));
        }
        for (const auto& z : fresh.Z)
            for (const auto& w : full.W)
                collect(full.W, next.W, join(w, z));
        for (const auto& p : next.W) keep(full.W, p);
        for (const auto& p : next.Z) keep(full.Z, p);
        fresh = std::move(next);
    }
    return full;
}

// 特別な黒い葉を一枚だけ含む。葉を持つ枝を最後に付ける。
Plain generate_marked(const Plain& plain) {
    Plain full;
    Family fresh;
    for (const auto& w : plain.W) {
        keep(fresh, join(w, black));
        if (w.f[slot("")] == missing) keep(fresh, join(w, vacant_black));
    }
    while (!fresh.empty()) {
        Family next;
        for (const auto& p : fresh) {
            if (!keep(full.W, p)) continue;
            Table q = join(black, p);
            if (!keep(full.Z, q)) continue;
            for (const auto& w : plain.W) {
                Table r = join(w, q);
                if (!covered(full.W, r)) keep(next, r);
            }
        }
        fresh = std::move(next);
    }
    return full;
}

// 以下は探索の履歴から独立に候補の有限族を確認する。
void verify(const Plain& plain, const Plain& marked) {
    assert(!truncate_values);
    size_t checks = 0, roots = 0;
    int w_min = 1000, z_min = 1000, ww_min = 1000, zz_min = 1000;
    int min_a = 1000, min_b = 1000;
    auto expect = [&](const Family& f, const Table& p) {
        assert(covered(f, p));
        ++checks;
    };
    auto test = [&](const Table& p, int& minimum) {
        int value = margin(p, 0);
        min_a = min(min_a, margin(p, 1));
        min_b = min(min_b, margin(p, -1));
        assert(min_a >= 2 && min_b >= 2);
        assert(value >= 0);
        minimum = min(minimum, value);
        ++roots;
    };
    expect(plain.W, white);
    for (const auto& w : plain.W) {
        expect(plain.Z, join(black, w));
        expect(marked.W, join(w, black));
        if (w.f[slot("")] == missing) expect(marked.W, join(w, vacant_black));
        for (const auto& z : plain.Z) {
            Table p = join(w, z);
            assert(p.f[slot("")] == missing);
            expect(plain.W, p);
        }
        for (const auto& z : marked.Z) expect(marked.W, join(w, z));
        test(w, w_min);
    }
    for (const auto& w : marked.W) {
        expect(marked.Z, join(black, w));
        test(w, ww_min);
    }
    for (const auto& z : plain.Z) {
        Table vacant;
        for (int i = 1; i < singles; i += 2) vacant.f[i] = z.f[i];
        for (int i = singles; i < slots; ++i) {
            auto [u, v] = pairs[i - singles];
            if (u % 2 && v % 2) vacant.f[i] = z.f[i];
        }
        test(vacant, z_min);
        for (const auto& w : plain.W) test(join(z, w), z_min);
        for (const auto& w : marked.W) test(join(z, w), zz_min);
    }
    cout << "prices " << min_a << " " << min_b << '\n';
    cout << "checks " << checks << " roots " << roots << '\n';
    cout << "margins " << w_min << " " << z_min << " " << ww_min << " " << zz_min << '\n';
}
}  // namespace

int main() {
#ifdef NDEBUG
    return 1;
#endif
    make_rules();
    cout << "rules " << rules.size() << " " << double_rules.size() << '\n';
    auto plain = generate_plain();
    auto marked = generate_marked(plain);
    cout << "plain " << plain.W.size() << " " << plain.Z.size()
         << " marked " << marked.W.size() << " " << marked.Z.size() << '\n';
    truncate_values = false;
    verify(plain, marked);
}
