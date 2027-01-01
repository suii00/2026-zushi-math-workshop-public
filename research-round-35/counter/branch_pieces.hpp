// 問題13。白黒間の森で用いる有限個の切替。check_branches.cpp から読む。
#pragma once
#include <bit>
#include <cstdint>
#include <map>
#include <unordered_map>
#include "../../research-round-34/matching/forest_tables.hpp"

namespace {

using Mask = uint32_t;
constexpr int limit_points = 20;
set<string> white_z;
map<string, Table> catalog;
set<string> registry;

// 番号は文字列の先頭から w, b が現れる順に 0 から付ける。
struct Piece {
    static constexpr Mask root = 1;
    int n = 0;
    Mask blackmask = 0;
    array<Mask, limit_points> adj{};
    array<vector<Mask>, word.size()> states;
    unordered_map<Mask, int> seen;
    unordered_map<uint64_t, int> memo;

    static Mask bit(int i) {
        assert(i >= 0 && i <= limit_points);
        return Mask(1) << i;
    }
    static Mask low(Mask x) { return x & -x; }

    int parse(const string& s, size_t& i) {
        assert(n < limit_points && i < s.size());
        int a = n++;
        char c = s[i++];
        assert(c == 'w' || c == 'b');
        if (c == 'b') blackmask |= bit(a);
        while (i < s.size() && s[i] == '(') {
            ++i;
            int b = parse(s, i);
            assert(i < s.size() && s[i] == ')');
            ++i;
            adj[a] |= bit(b);
            adj[b] |= bit(a);
        }
        return a;
    }

    Mask around(Mask p) const {
        Mask a = 0;
        for (; p; p -= low(p)) a |= adj[countr_zero(p)];
        return a;
    }
    template<class Visit>
    void jumps(Mask p, Visit visit) {
        // 中点 x、出発点 y、着地点 h を選ぶ。
        for (Mask x = p; x; x -= low(x)) {
            Mask a = adj[countr_zero(x)];
            for (Mask y = a & p; y; y -= low(y))
                for (Mask h = a & ~p; h; h -= low(h))
                    visit(p ^ low(x) ^ low(y) ^ low(h));
        }
    }

    void extend(int k, Mask p) {
        if (seen[p] == k + 1) return;
        seen[p] = k + 1;
        states[k].push_back(p);
        jumps(p, [&](Mask u) { extend(k, u); });
    }

    // 禁止点を空のまま保ち、O だけで白点のみにしたときの最大駒数。
    int finish(Mask p, Mask avoid) {
        if (p & avoid) return -1;
        if (!(p & blackmask)) return popcount(p);
        auto key = (uint64_t(avoid) << limit_points) | p;
        auto it = memo.find(key);
        if (it != memo.end()) return it->second;
        int best = -1;
        jumps(p, [&](Mask u) { best = max(best, finish(u, avoid)); });
        memo.emplace(key, best);
        return best;
    }

    void prepare(const string& s, bool chords = false) {
        size_t i = 0;
        parse(s, i);
        assert(i == s.size());
        if (chords) {
            assert(s == arm);
            for (int j : {5, 9}) {
                adj[3] |= bit(j);
                adj[j] |= bit(3);
            }
        }
        extend(0, bit(n) - 1);
        for (int k = 1; k < int(word.size()); ++k) {
            int prev = slot(word[k].substr(0, word[k].size() - 1)) / 2;
            assert(prev < k);
            char op = word[k].back();
            for (Mask p : states[prev]) {
                if (op == 'C' && !(p & root)) extend(k, p | root);
                if (!(p & root)) continue;
                if (op == 'D') extend(k, p ^ root);
                if (op == 'U' || op == 'L') {
                    Mask left = adj[0] & (op == 'U' ? p : ~p);
                    for (; left; left -= low(left)) extend(k, p ^ root ^ low(left));
                }
            }
        }
    }

    int score(int pieces, int paid) const {
        return 2 * n + 10 * (pieces - n + popcount(blackmask)) - 5 * paid;
    }

    // p は基本手順の終点。黒駒 b のうち t を切替可能と見なしてみる。
    void switch_plan(int k, Mask p, Mask b, Mask t, Table& out) {
        if (memo.size() > 300000) memo.clear();
        Mask other = b ^ t;
        Mask shared = around(t) & around(other) & ~blackmask;
        Mask private_set = shared ? b : t;
        for (Mask v = private_set; v; v -= low(v)) {
            Mask bad = blackmask | around(b ^ low(v));
            if (!(adj[countr_zero(v)] & ~bad)) return;
        }
        for (int star = 0; star < 2; ++star) {
            if (star && (p & root)) continue;
            if (star && !(root & blackmask) && (adj[0] & private_set)) continue;
            int cap = score(popcount(p), popcount(other));
            int& best = out.f[2 * k + star];
            // x の駒を始点に使う。x 以外の黒駒は、動かしても残してもよい。
            for (Mask x = t; x && cap > best; x = (x - 1) & t) {
                Mask left = b ^ x;
                Mask avoid = left | (around(left) & ~blackmask);
                if (star && !(root & blackmask)) avoid |= root;
                int value = missing;
                for (Mask q : states[k]) {
                    if ((q & b) != b) continue;
                    int lim = score(popcount(q) - popcount(x), popcount(other));
                    if (lim <= max(best, value)) continue;
                    int white = finish(q ^ b, avoid);
                    if (white < 0) continue;
                    value = max(value, score(white + popcount(left), popcount(other)));
                    if (value >= cap) break;
                }
                cap = min(cap, value);
            }
            best = max(best, cap);
        }
    }

    Table offers(const string& s, bool clear_high) {
        prepare(s);
        Mask high = 0;
        if (clear_high)
            for (int i = 0; i < n; ++i)
                if (popcount(adj[i] & ~blackmask) >= 3) high |= bit(i);
        int stable = 0;
        Table out;
        for (int k = 0; k < int(word.size()); ++k) {
            for (Mask p : states[k]) {
                Mask b = p & blackmask;
                if (b & high) continue;
                if (around(b) & p & ~blackmask) continue;
                int plain = score(popcount(p), popcount(b));
                if (!b && !(blackmask & root) && n % 5 == 3 && plain >= -4) {
                    if (word[k] == "D") stable |= (p & root) ? 1 : 2;
                    if (word[k] == "U" && !(p & root)) stable |= 4;
                }
                out.f[2 * k] = max(out.f[2 * k], plain);
                if (!(p & root)) out.f[2 * k + 1] = max(out.f[2 * k + 1], plain);
                if (b & root) continue;
                for (Mask t = b; t; t = (t - 1) & b) switch_plan(k, p, b, t, out);
            }
        }
        if (stable == 7) white_z.insert(s);
        return out;
    }
};

const string arm_left = arm.substr(0, 3) + "(w)" + arm.substr(3);
const string arm_right = arm.substr(0, arm.size() - 1) + "(w))";
const string z_left = "w(b(w(b(w))(b(w)(w))))";
const string z_right = "w(b(w(b(w)(w))(b(w))))";

// 各点で末尾の子を零個以上除いた形も登録する。
void collect(const string& s) {
    assert(s.size() <= 3 * limit_points - 2);
    for (size_t i = 0; i < s.size(); ++i) {
        if (s[i] != 'w' && s[i] != 'b') continue;
        int depth = 0;
        for (size_t j = i; j < s.size(); ++j) {
            depth += (s[j] == '(') - (s[j] == ')');
            if (depth < 0) break;
            if (depth == 0) registry.insert(s.substr(i, j - i + 1));
        }
    }
}

void make_catalog(bool clear_high) {
    const string h = "w(b(w(b(w(b(w))))))(b(w(b(w(b(w))))))";
    const string g = "w(b(" + h + "))";
    for (auto& s : {arm, arm_left, arm_right, z_left, z_right,
                    "w(b(w)(" + g + "))", "w(b(" + g + ")(w))"}) collect(s);
    for (auto s : {
        "b(w(b(w(b(w))(b(w)(w)))))",
        "b(w(b(w(b(w(b(w(b(w(b(w))))(b(w(b(w)))))))))))",
        "b(w(b(w(b(w(b(w(b(w(b(w)(w))))(b(w(b(w)))))))))))",
        "b(w(b(w(b(w(b(w(b(w(b(w))))(b(w(b(w)(w)))))))))))",
        "b(w(b(w(b(w(b(w(b(w(b(w)))))(w(b(w(b(w)))))))))))",
        "b(w(b(w(b(w(b(w(b(w(b(w(b(w)(w))(b(w)(w)))))))))))))",
        "b(w(b(w(b(w(b(w(b(w))(b(w)))))(w(b(w(b(w))(b(w)))))))))",
        "b(w(b(w(b(w(b(w(b(w(b(w)))(w(b(w)))))))(w(b(w(b(w)))))))))",
        "b(w(b(w(b(w(b(w(b(w)(w(b(w(b(w)(w(b(w(b(w)))))))))))))))))",
        "b(w(b(w(b(w(b(w(b(w)))(w(b(w)))))))))(w(b(w(b(w(b(w)))))))",
        "b(w(b(w(b(w(b(w(b(w)))))(w(b(w(b(w(b(w)))(w(b(w)))))))))))",
        "b(w(b(w(b(w(b(w)))))))(w(b(w(b(w(b(w(b(w)))(w(b(w)))))))))",
        "w(b(w(b(w(b(w(b(w(b(w(b(w)))))))(w(b(w(b(w(b(w))))))))))))",
        "w(b(w(b(w(b(w)))))(w(b(w(b(w(b(w(b(w))))(b(w(b(w))))))))))",
        "w(b(w(b(w)(w(b(w(b(w)(w(b(w(b(w)(w(b(w(b(w))))))))))))))))",
    }) collect(s);
    for (auto& s : registry) {
        if (s.size() < 7) continue;
        Table p = Piece{}.offers(s, clear_high);
        if (*max_element(p.f.begin(), p.f.end()) != missing) catalog.emplace(s, p);
    }
    cout << "registered " << registry.size() << " local " << catalog.size()
         << " white " << white_z.size() << '\n';
}

void check_arm() {
    Piece a, h;
    a.prepare(arm);
    h.prepare(arm, true);
    assert(a.n == 13 && a.blackmask == h.blackmask);
    bool d = false;
    for (Mask p : a.states[1])
        if (!(p & a.blackmask) && (p & 1) && popcount(p) >= 4) d = true;
    assert(d);
    assert((a.adj[3] & a.bit(2)) && (a.adj[5] & a.bit(6)));
    for (int k : {2, 7}) {
        assert(word[k] == (k == 2 ? "U" : "UC"));
        int need = k == 2 ? 4 : 5;
        Mask avoid = k == 2 ? 1 : 0;
        bool white_only = false;
        for (Mask p : h.states[k])
            if (!(p & (h.blackmask | avoid)) && popcount(p) >= need) white_only = true;
        assert(white_only);
        Mask pair_mask = a.bit(3) | a.bit(5);
        bool normal = false;
        for (Mask p : a.states[k])
            if ((p & a.blackmask) == pair_mask && !(p & (a.around(pair_mask) | avoid))
                && popcount(p) >= need) normal = true;
        assert(normal);
        cout << "arm " << word[k];
        for (Mask lost = pair_mask; lost; lost = (lost - 1) & pair_mask) {
            int best = -1;
            for (Mask p : a.states[k])
                if ((p & lost) == lost) best = max(best, a.finish(p ^ lost, avoid));
            cout << " " << lost << "=" << best;
            assert(best >= need + (lost == pair_mask));
        }
        cout << '\n';
    }
}

// 白点 0 から始まる鎖 0,...,n-1。n-3 に A、n-1 に Z を付ける。
// i は根の操作の消費数。e は Z で未着手、U、UC の三状態、a は A で D を使った印。
struct Fork {
    int n, full, hi, black;
    int b = 0, x = 0, left = 0, avoid = 0, ans = missing;
    string w;
    vector<unsigned char> seen;

    explicit Fork(int length) : n(length), full((1 << n) - 1),
        hi(1 << (n - 1)), black(2 * full / 3), seen((1 << n) * 3 * 2 * 5 * 2) {
        assert(n == 6 || n == 8);
    }

    void visit(int m, int e, int a, int i, bool post) {
        assert(0 <= m && m <= full && 0 <= e && e <= 2 && 0 <= a && a <= 1);
        assert(0 <= i && i <= int(w.size()) && i <= 4);
        int j = ((((m * 3 + e) * 2 + a) * 5 + i) * 2 + int(post));
        if (seen.at(j)) return;
        seen[j] = 1;
        auto step = [&](int q, int f, int h) {
            if (post && (((q ^ m) & avoid) || ((left & hi) && f != e))) return;
            visit(q, f, h, i, post);
        };
        if (post) {
            if ((m & avoid) != left) return;
            if ((m & black) == left && e && a && (!(left & hi) || e == 1)) {
                int q = 2 * n + 10 * (popcount(unsigned(m)) - n / 2) - 4 + 10 * (e == 2);
                ans = max(ans, q);
            }
            if (!x) return;
        } else if (i == int(w.size())) {
            if ((m & b) == b && (x || ((m & black) == b && a && e)))
                visit(m ^ x, e, a, i, true);
        } else {
            char c = w[i];
            if ((c == 'D' && (m & 1)) || (c == 'C' && !(m & 1)))
                visit(m ^ 1, e, a, i + 1, false);
            if ((c == 'U' && (m & 3) == 3) || (c == 'L' && (m & 3) == 1))
                visit(m ^ 3, e, a, i + 1, false);
        }
        for (int k = 0; k < n - 2; ++k) {
            int v = (m >> k) & 7;
            if (v == 3 || v == 6) step(m ^ (7 << k), e, a);
        }
        // Z.U で鎖の端を埋める。Z.C は端と手前の二駒を使う。
        if (!e && !(m & hi)) step(m | hi, 1, a);
        int edge = hi | (hi >> 1);
        if (e == 1 && (m & edge) == edge) step(m ^ edge, 2, a);
        // A.D は n-3 を越えて両隣のどちらかへ跳ぶ。
        if (!a && (m & (hi >> 2)))
            for (int h : {hi >> 3, hi >> 1})
                if (!(m & h)) step(m ^ (hi >> 2) ^ h, e, 1);
    }

    Table run(int anchors, int fired) {
        b = anchors;
        x = fired;
        left = b ^ x;
        assert((n == 6 && b == 32) || (n == 8 && (b == 128 || b == 130)));
        assert(!(x & ~b));
        Table t;
        for (int j = 0; j < singles; ++j) {
            bool star = j % 2;
            if (star && (b & 2)) continue;
            ans = missing;
            avoid = ((left | left << 1 | left >> 1) & full) | int(star);
            w = word[j / 2];
            fill(seen.begin(), seen.end(), 0);
            visit(full, 0, 0, 0, false);
            t.f[j] = ans;
        }
        return t;
    }
};

Table simple(const Table& a, const Table& b) {
    Table p;
    for (auto [i, j, k] : rules) p.f[k] = max(p.f[k], add(a.f[i], b.f[j]));
    for (int k = 0; k < singles; k += 2) p.f[k] = max(p.f[k], p.f[k + 1]);
    return p;
}

// 中心の黒点を必ず空にする。白い根は一点。子を付ける順を両方試す。
Table wedge(const Table& a, const Table& b) {
    auto vacant = vertex(missing, 2), w = vertex(2, -8);
    auto x = simple(w, simple(simple(vacant, a), b));
    auto y = simple(w, simple(simple(vacant, b), a));
    for (int k = 0; k < singles; ++k) x.f[k] = max(x.f[k], y.f[k]);
    return x;
}

void check_forks() {
    Fork s(6), e(8);
    for (int x : {0, 32}) {
        auto t = s.run(32, x);
        for (int k : {2, 3, 4}) assert(t.f[k] >= -2);
        assert(t.f[6] >= 8);
    }
    Table h;
    h.f[2] = 4;
    for (int x : {0, 128}) {
        auto t = e.run(128, x);
        for (int i : {2, 6, 20, 21, 22, 26, 30}) assert(t.f[i] >= 2);
        for (int i : {3, 4, 8, 9, 23, 24, 27, 28, 29}) assert(t.f[i] >= -8);
        auto p = wedge(t, h);
        for (int i : {2, 4, 11, 14, 15}) assert(p.f[i] >= 0);
        assert(p.f[10] >= 10);
        for (int y : {0, 2, 128, 130}) {
            auto q = wedge(t, e.run(130, y));
            for (int i : {2, 3, 4, 5}) assert(q.f[i] >= -2);
            for (int i : {6, 14}) assert(q.f[i] >= 8);
        }
    }
    cout << "forks S=2 E=2 EH=2 EE=8\n";
}

}  // namespace
