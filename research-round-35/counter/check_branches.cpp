// 問題13。白黒間が森、黒の白隣点が二以上、黒黒辺は任意。C++20、外部入力なし。
#include "branch_pieces.hpp"

namespace {
enum Type { White, Free, One, Many, Fixed, First, Complete };
#ifdef CLEAR_HIGH
// 白い隣点が木で三つ以上ある黒点を空にする。Fixed, First, Many は
// その黒点に白い子を零、一、二以上付けた所。Complete は黒根の完成形。
constexpr bool clear_high = true;
constexpr int count_types = 7;
constexpr array<array<Type, 3>, 10> actions{{
    {White, One, White}, {White, Many, White},
    {Fixed, White, First}, {First, White, Many}, {Many, White, Many},
    {Free, White, One}, {Free, Complete, Free}, {Fixed, Complete, Fixed},
    {One, White, Complete}, {Many, White, Complete}
}};
#else
constexpr bool clear_high = false;
constexpr int count_types = 4;
constexpr array<array<Type, 3>, 6> actions{{
    {White, One, White}, {White, Many, White}, {Free, White, One},
    {One, White, Many}, {Many, White, Many}, {Free, Many, Free}
}};
#endif
constexpr Type black_root = clear_high ? Complete : Many;

// matching/check_triples.cpp と同じ選択。和の保証が強い場合に二重の同期を足す。
using Double = array<int, 7>;
array<vector<Double>, slots> on_left, on_right;

Table product(const Table& a, const Table& b) {
    Table p;
    for (auto [i, j, k] : rules)
        p.f[k] = max(p.f[k], add(a.f[i], b.f[j]));
    auto offer = [&](const Double& entry) {
        auto [i, j, s, u, v, t, k] = entry;
        int x = s < 0 ? add(a.f[i], a.f[j]) : a.f[s];
        int y = t < 0 ? add(b.f[u], b.f[v]) : b.f[t];
        int z = add(x, y);
        p.f[k] = max(p.f[k], k < singles ? half(z) : z);
    };
    for (int i = singles; i < slots; ++i) {
        auto [x, y] = pairs[i - singles];
        if (a.f[i] > add(a.f[x], a.f[y]))
            for (const auto& e : on_left[i]) offer(e);
        if (b.f[i] > add(b.f[x], b.f[y]))
            for (const auto& e : on_right[i]) offer(e);
    }
    for (int k = 0; k < singles; k += 2)
        p.f[k] = max(p.f[k], p.f[k+1]);
    auto sums_from_singles = [&] {
        for (int k = singles; k < slots; ++k) {
            auto [x, y] = pairs[k - singles];
            p.f[k] = max(p.f[k], add(p.f[x], p.f[y]));
        }
    };
    sums_from_singles();
    int residue = (a.tag.at(0) - '0' + b.tag.at(0) - '0') % 5;
    p.tag = to_string(residue);
    for (int k = 0; k < slots; ++k) {
        int mult = k < singles ? 1 : 2;
        if (truncate_values)
            p.f[k] = p.f[k] < -36 * mult ? missing : min(p.f[k], 30 * mult);
        if (p.f[k] != missing)
            p.f[k] += ((2 * mult * residue - p.f[k]) % 5 + 5) % 5;
    }
    sums_from_singles();
    return p;
}

enum Mark {
    Nil, W0, B0, BW0, TreeZ, BZ, BZZ, TreeA, BA, BAA, WBAA, BWBAA, Special,
    BS, E16, BE16, BE2, E34, H, BH, BHH, WHH, BWHH, Wide18
};

Mark graft(Mark l, Mark r) {
    if (l == B0 && r == W0) return BW0;
    if (l == W0 && (r == BW0 || r == BZZ)) return TreeZ;
    if (l == B0 && r == TreeZ) return BZ;
    if (l == BZ && r == TreeZ) return BZZ;
    if (l == W0 && r == BZ) return TreeA;
    if (l == B0 && r == TreeA) return BA;
    if (l == BA && r == TreeA) return BAA;
    if (l == W0 && r == BAA) return WBAA;
    if (((l == B0 || l == BW0) && r == WBAA) || (l == BWBAA && r == W0)) return BWBAA;
    if (l == W0 && r == BWBAA) return Special;
    if (l == B0 && r == Special) return BS;
    if (l == W0 && r == BS) return E16;
    if (l == B0 && r == E16) return BE16;
    if (l == BE16 && r == E16) return BE2;
    if (l == W0 && r == BE2) return E34;
    if (l == W0 && r == BA) return H;
    if (l == B0 && r == H) return BH;
    if (l == BH && r == H) return BHH;
    if (l == W0 && r == BHH) return WHH;
    if (((l == B0 || l == BW0) && r == WHH) || (l == BWHH && r == W0)) return BWHH;
    if (l == W0 && r == BWHH) return Wide18;
    return Nil;
}

struct Row {
    Table t;
    string name;
    Mark mark = Nil;
    bool blocked = false;
    array<int, 7> path{missing, missing, missing, missing, missing, missing, missing};

    int residue() const { return t.tag.at(0) - '0'; }
    bool covers(const Row& q) const {
        if (mark != Nil && mark != q.mark) return false;
        if (blocked && !q.blocked) return false;
        for (int i = 0; i < 7; ++i)
            if (path[i] > q.path[i]) return false;
        return t.covers(q.t) && (name.empty() || name == q.name);
    }
};
using Sets = array<array<vector<Row>, 5>, count_types>;

Sets initial() {
    Sets t;
    for (Type k : {White, Free, Fixed}) {
        if (k == Fixed && !clear_high) continue;
        Row a;
        a.mark = k == White ? W0 : B0;
        a.name = k == White ? "w" : "b";
        a.t = k == White ? vertex(2, -8) : vertex(k == Fixed ? missing : 7, 2);
        a.t.tag = "1";
        t[k][1].push_back(a);
    }
    return t;
}

void refresh_sums(Table& t) {
    for (int j = singles; j < slots; ++j) {
        auto [u, v] = pairs[j - singles];
        t.f[j] = max(t.f[j], add(t.f[u], t.f[v]));
    }
}

Row combine_rows(const Row& a, const Row& b, Type l, Type r) {
    Row c;
    c.blocked = (r == White && b.mark != W0);
    Table d = b.t;
    if ((l == Free || l == Fixed) && r == black_root) drop_star(d);
    c.t = product(a.t, d);
    auto& f = c.t.f;
    int m = c.residue();
    if (!a.name.empty() && !b.name.empty()) {
        string s = a.name + "(" + b.name + ")";
        if (registry.contains(s)) c.name = s;
        auto it = catalog.find(s);
        if (it != catalog.end()) {
            // 根に今後付く白点は局所形からは見えない。型でも根空を課す。
            bool vacant = clear_high && (l == Fixed || l == First || l == Many);
            for (int k = 0; k < singles; ++k)
                f[k] = max(f[k], it->second.f[k | int(vacant)]);
            refresh_sums(c.t);
        }
    }

    // Z とその上の分岐。余分な白葉は枚数を 5 で割った余りだけ数える。
    c.mark = graft(a.mark, b.mark);
    if (c.name == arm || c.name == arm_left || c.name == arm_right) {
        int e = c.name == arm ? 0 : 2;
        if (!e) c.mark = TreeZ;
        for (int k : {2, 4, 5}) f[k] = max(f[k], -4 + e);
        f[14] = max(f[14], 6 + e);
    }
    if (c.name == z_left || c.name == z_right || white_z.contains(c.name)) c.mark = TreeZ;
    if (c.mark == Wide18) {
        f[2] = max(f[2], 1 + 2 * ((m + 2) % 5));
        c.mark = Nil;
    }
    if (c.mark == TreeZ && b.mark != BW0 && c.name != arm) {
        for (int k : {2, 3, 4, 5}) f[k] = max(f[k], -4);
        for (int k : {6, 14}) f[k] = max(f[k], 6);
    }
    if (c.mark == Special) {
        int extra = 2 * ((m + 1) % 5);
        for (int k : {2, 3, 4}) f[k] = max(f[k], -2 + extra);
        f[6] = max(f[6], 8 + extra);
    }
    if (c.mark == E16) {
        int extra = 2 * ((m + 4) % 5);
        for (int k : {2, 6, 20, 21, 22, 26, 30}) f[k] = max(f[k], 2 + extra);
        for (int k : {3, 4, 8, 9, 23, 24, 27, 28, 29}) f[k] = max(f[k], -8 + extra);
    }
    if (c.mark == E34) {
        int extra = 2 * ((m + 1) % 5);
        for (int k : {2, 3, 4, 5}) f[k] = max(f[k], -2 + extra);
        for (int k : {6, 14}) f[k] = max(f[k], 8 + extra);
    }

    // 白一点に付けると D+UD*, D+DU*。黒一点に付けて U*+DU*, U*+UD* に戻す。
    if (a.mark == W0 && (r == One || r == Many)) {
        c.path[5] = max(add(-6, b.t.f[53]), add(f[2], f[17]));
        c.path[6] = max(add(-6, b.t.f[54]), add(f[2], f[13]));
    }
    if (a.mark == B0 && r == White) {
        for (int j = 0; j < 2; ++j) f[53 + j] = max(f[53 + j], add(4, b.path[5 + j]));
        c.path[0] = b.t.f[4];
        c.path[2] = b.path[1];
        if (b.residue() == 2 && b.t.f[2] >= 4) c.path[3] = 4;
    }

    // E と、点数が 2 mod 5 で D が 4 以上の白根部分を一つずつ付ける。
    if (a.mark == BE16 && r == White && b.residue() == 2 && b.t.f[2] >= 4)
        c.path[4] = 4;
    if (b.mark == E16 && l == (clear_high ? First : One))
        c.path[4] = max(c.path[4], a.path[3]);
    if (a.mark == W0 && r == Many && b.path[4] != missing) {
        for (int k : {2, 4, 11, 14, 15}) f[k] = max(f[k], 2 * m);
        f[10] = max(f[10], 10 + 2 * m);
    }

    // 先頭の四点 w-b-w-b を使う UC。
    if (a.mark == W0 && r == One) {
        c.path[1] = b.path[0];
        f[14] = max(f[14], add(-2, b.path[2]));
        refresh_sums(c.t);
    }
    return c;
}

template<class Insert>
void step(const Sets& left, const Sets& right, Insert insert) {
    for (auto [l, r, out] : actions)
        for (auto& as : left[l]) for (auto& bs : right[r])
            for (auto& a : as) for (auto& b : bs) {
                if (a.blocked && r == White && b.mark == W0) continue;
                Row c = combine_rows(a, b, l, r);
                insert(out, c.residue(), c);
            }
}

Sets generate() {
    Sets t = initial(), fresh = t;
    for (int k = 1; k <= 120; ++k) {
        Sets next;
        auto save = [&](Type out, int i, const Row& c) {
            if (!covered(t[out][i], c)) keep(next[out][i], c);
        };
        step(t, fresh, save);
        step(fresh, t, save);
        bool changed = false;
        for (int j = 0; j < count_types; ++j)
            for (int i = 0; i < 5; ++i)
                for (auto& p : next[j][i]) changed |= keep(t[j][i], p);
        if (!changed) {
            cout << "generations " << k << endl;
            return t;
        }
        fresh = std::move(next);
    }
    assert(false);
    return {};
}

void verify(const Sets& t) {
    truncate_values = false;
    auto base = initial();
    for (int j = 0; j < count_types; ++j) {
        cout << array{"White", "Free", "One", "Many", "Fixed", "First", "Complete"}[j];
        size_t count = 0;
        array<int, 5> best;
        best.fill(10000);
        for (int i = 0; i < 5; ++i) {
            auto& rows = t[j][i];
            cout << " " << rows.size();
            count += rows.size();
            for (auto& p : base[j][i]) assert(covered(rows, p));
            for (auto& p : rows) {
                assert(p.residue() == i);
                for (int k = 0; k < slots; ++k) {
                    int x = p.t.f[k], mult = k < singles ? 1 : 2;
                    if (x == missing) continue;
                    assert(-160 <= x && x <= 160);
                    assert((x - 2 * mult * i) % 5 == 0);
                }
                for (int x : p.path) assert(x == missing || (-160 <= x && x <= 160));
                if (j == White || j == black_root) {
                    int v = margin(p.t, 0);
                    assert(v >= 2 * i - 5);
                    best[i] = min(best[i], v);
                }
            }
        }
        cout << " total " << count;
        if (j == White || j == black_root) {
            cout << " margins";
            for (int x : best) cout << " " << x;
        }
        cout << endl;
    }
    int64_t checks = 0;
    step(t, t, [&](Type out, int i, const Row& c) {
        assert(covered(t[out][i], c));
        ++checks;
    });
    cout << "closed " << checks << endl;
}

void prepare_branches() {
    make_rules();
    assert(pair_slot(slot("U*"), slot("DU*")) == 53);
    assert(pair_slot(slot("U*"), slot("UD*")) == 54);
    for (auto& e : double_rules) {
        if (e[2] >= singles) on_left[e[2]].push_back(e);
        if (e[5] >= singles) on_right[e[5]].push_back(e);
    }
    check_arm();
    check_forks();
    make_catalog(clear_high);
}
}  // namespace

#ifndef BRANCH_LIBRARY
int main() {
    prepare_branches();
    verify(generate());
}
#endif
