// 第32巡 Collision.md に続く六手領域の局所交換。C++20、assert 有効。
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <compare>
#include <iostream>
#include <set>
#include <vector>

using namespace std;

#ifdef NDEBUG
#error Assertions must be enabled.
#endif

int bit(int i) { return 1 << i; }
int low(int x) { return x & -x; }
int id(int x) { assert(x); return countr_zero(unsigned(x)); }
int pop(int x) { return popcount(unsigned(x)); }
int edge(int i, int j) {
    assert(i != j && 0 <= i && i < 6 && 0 <= j && j < 6);
    if (i > j) swap(i, j);
    return bit(j * (j - 1) / 2 + i);
}

// p は常に 0。拡張した二点領域では u=1, t=2。
struct Case {
    int seed, graph, ports;
    vector<int> labels, exits;
    auto operator<=>(const Case&) const = default;
};

bool extended;
int k, full, width, b, seed;
set<Case> cases;
long long raw;
vector<int> in, out;
int y[6];

// 局所入力のみを持つ手を加える。外の手の中身は保存する。
void add_exits(Case& p, int minimum) {
    Case t = p;
    for (int i = 0; i < k; i++) if (y[i] > 1) t.ports |= bit(i);
    sort(t.labels.begin(), t.labels.end());
    assert(t.labels.size() + t.exits.size() <= 4);
    bool keep = !extended || (!(t.ports & 6) && !(t.graph & edge(0, 2)));
    for (int i = 0; i < k; i++)
        if (find(in.begin(), in.end(), i) == in.end() &&
            find(t.exits.begin(), t.exits.end(), i) == t.exits.end())
            keep = false;
    if (keep) {
        raw++;
        cases.insert(t);
    }
    for (int i = minimum; i < k; i++) if (y[i] > 1) {
        p.exits.push_back(i);
        y[i]--;
        add_exits(p, i);
        y[i]++;
        p.exits.pop_back();
    }
}

// 局所出力だけの情報を、必要辺、必要な P、外への印に展開。
void geometry(int r, Case p) {
    if (r == b) {
        add_exits(p, 0);
        return;
    }
    int i = in[r], v = out[r];
    if (pop(v) == 2) {
        for (int z = v; z; z ^= low(z)) {
            int j = id(z), h = id(v ^ bit(j));
            Case q = p;
            q.graph |= edge(i, j) | edge(j, h);
            geometry(r + 1, q);
        }
    } else {
        int j = id(v);
        Case q = p;
        q.graph |= edge(i, j);
        q.ports |= bit(j);
        geometry(r + 1, q);
        q = p;
        q.ports |= bit(i) | bit(j);
        geometry(r + 1, q);
        q = p;
        q.graph |= edge(i, j);
        q.labels.push_back(bit(j));         // i-j-外
        geometry(r + 1, q);
        q = p;
        q.labels.push_back(bit(i) | bit(j)); // i-外-j
        geometry(r + 1, q);
    }
}

void choose_outputs(int r) {
    if (r == b) {
        for (int i = 0; i < k; i++) {
            y[i] = (seed >> i) & 1;
            for (int d = 0; d < b; d++)
                y[i] += ((out[d] >> i) & 1) - (in[d] == i);
            if (y[i] < 1) return;
        }
        for (int u = 1; u < full; u++) {
            int e = bool(seed & u);
            for (int d = 0; d < b; d++)
                e += bool(out[d] & u) && !(bit(in[d]) & u);
            if (e < 2 - (extended && (u & 3) == 3)) return;
        }
        int g = width == 2 ? edge(id(seed), id(seed ^ low(seed))) : 0;
        if (extended) g |= edge(0, 1) | edge(1, 2);
        geometry(0, {seed, g, 1, {}, {}});
        return;
    }
    for (int v = 1; v < full; v++) {
        if ((v & bit(in[r])) || pop(v) > 2 || (extended && (v & 3))) continue;
        if (r && in[r - 1] == in[r] && v < out[r - 1]) continue;
        out.push_back(v);
        choose_outputs(r + 1);
        out.pop_back();
    }
}

void choose_inputs(int minimum) {
    if (int(in.size()) == b) {
        auto saved = in;
        if (!extended) sort(in.begin(), in.end());
        choose_outputs(extended ? 3 : 0);
        in = saved;
        return;
    }
    for (int i = minimum; i < k; i++) {
        in.push_back(i);
        choose_inputs(i);
        in.pop_back();
    }
}

void enumerate() {
    cases.clear();
    raw = 0;
    for (seed = 1; seed < full; seed++) if (pop(seed) == width) {
        if (extended) {
            if (seed & 3) continue;
            for (int h = 2; h < k; h++) {
                in = {2, 0, 1};
                out = {3, bit(1) | bit(h), 1};
                choose_inputs(2);
            }
        } else {
            // p を固定した置換で、p が入るかどうかの二通り。
            if (seed != bit(width) - 1 && seed != bit(width + 1) - 2) continue;
            in.clear();
            out.clear();
            for (int i = 0; i < k; i++) in.push_back(i);
            if (width == 1) in.push_back(id(seed));
            assert(int(in.size()) <= b);
            choose_inputs(0);
        }
    }
}

// mark は外に対して保つ一回の出現。u,v は局所的な入力と出力。
// buddy>=0 なら、移動先候補 buddy の隣にある終駒 q を別添字 k とする。
struct Move {
    int u, v, mark, give;
    auto operator<=>(const Move&) const = default;
};
constexpr int source = 16;
constexpr int states = 1 << 13;
constexpr int holes = 127;
constexpr int bonus = 1 << 12;

vector<Move> actions(const Case& p, int buddy) {
    int l = p.labels.size();
    set<Move> moves = {{0, p.seed, source, 0}, {0, 1, 0, 1}};
    for (int j = 0; j < int(p.exits.size()); j++)
        moves.insert({bit(p.exits[j]), 0, bit(l + j), 0});
    for (int j = 0; j < k; j++) {
        for (int c = 0; c < l; c++) if (bit(j) & p.labels[c]) {
            if (bit(j) & p.ports) moves.insert({0, bit(j), bit(c), 0});
            for (int i = 0; i < k; i++)
                if (i != j && ((p.labels[c] & bit(i)) || (p.graph & edge(i, j))))
                    moves.insert({bit(i), bit(j), bit(c), 0});
        }
        for (int h = 0; h < k; h++) if (h != j) {
            bool near = p.graph & edge(j, h);
            if ((p.ports & bit(j)) && (near || (p.ports & bit(h))))
                moves.insert({bit(h), bit(j), 0, near && j == 0});
            if (!near) continue;
            if (p.ports & bit(j)) moves.insert({0, bit(j) | bit(h), 0, 0});
            for (int i = 0; i < k; i++)
                if (i != j && i != h && (p.graph & edge(i, j)))
                    moves.insert({bit(i), bit(j) | bit(h), 0, 0});
            if (j == buddy) {
                moves.insert({bit(k), bit(j) | bit(h), 0, 0});
                moves.insert({bit(h), bit(j) | bit(k), 0, 0});
            }
        }
    }
    return {moves.begin(), moves.end()};
}

struct Record { int d, prev; Move move; };
Record hist[states];
int queue_data[states];

// 見つけた各証拠を、実行順序を使わず、回数と全ての切断で再検査。
void verify(const Case& p, int buddy, int goal) {
    int n = k + (buddy >= 0);
    int marks = 0, count = 0, consumed = 0, offer = 0;
    int balance[7] = {};
    int spare = full ^ (goal & holes);
    int allowed = full | (buddy >= 0 ? bit(k) : 0);
    vector<Move> certificate;
    for (int z = goal; hist[z].prev >= 0; z = hist[z].prev) {
        Move a = hist[z].move;
        assert(!(a.u & a.v) && !((a.u | a.v) & ~allowed));
        assert(pop(a.u) <= 1 && pop(a.v) <= 2 && pop(a.mark) <= 1);
        assert(!(a.mark & marks));
        count++;
        marks |= a.mark;
        consumed |= a.u;
        offer |= a.give;
        for (int i = 0; i < n; i++)
            balance[i] += ((a.v >> i) & 1) - ((a.u >> i) & 1);
        certificate.push_back(a);
    }
    assert(marks == (source | (bit(p.labels.size() + p.exits.size()) - 1)));
    assert(count <= 1 + b + int(p.exits.size()));
    assert(pop(spare) <= 1 && (!spare || buddy < 0) && (spare != 1 || offer));
    for (int i = 0; i < k; i++) {
        int minimum = !(spare & bit(i));
        assert(balance[i] >= minimum);
        assert((p.ports & bit(i)) || balance[i] == minimum);
    }
    if (buddy >= 0) {
        assert(balance[k] == 0);
        spare = bit(k);
    }
    for (int x = consumed; x; x = (x - 1) & consumed) {
        int e = 0;
        for (Move a : certificate) e += bool(x & a.v) && !(x & a.u);
        assert(e + bool(x & spare) >= 2);
    }
}

enum { NONE, FILL, GIVE, SHIFT, EXCEPTION };
struct Result { int mode, choices; };

Result search(const Case& p, int buddy = -1) {
    auto moves = actions(p, buddy);
    int used = p.labels.size() + p.exits.size();
    int budget = 1 + b + int(p.exits.size());
    int first = (source | (bit(used) - 1)) << 7;
    int head = 0, tail = 1;
    hist[first] = {1, -1, {}};
    queue_data[0] = first;
    int mode = NONE, choices = 0;
    while (head < tail) {
        int x = queue_data[head++], y0 = x & holes, left = (x >> 7) & 31;
        if (left == 0) {
            if (y0 == full) {
                verify(p, buddy, x);
                mode = FILL;
                break;
            }
            if (buddy < 0 && y0 == full - 1 && (x & bonus)) {
                verify(p, buddy, x);
                mode = GIVE;
            } else if (buddy < 0 && (y0 & 1) && pop(y0) == k - 1) {
                verify(p, buddy, x);
                choices |= full ^ y0;
                if (mode == NONE) mode = SHIFT;
            }
        }
        if (hist[x].d > budget) continue;
        for (Move a : moves) {
            if ((a.mark & left) != a.mark || (a.u & y0) != a.u ||
                (y0 & a.v & ~p.ports)) continue;
            int z = ((y0 ^ a.u) | a.v) | ((left ^ a.mark) << 7)
                  | (x & bonus) | (a.give ? bonus : 0);
            assert(0 <= z && z < states);
            if (hist[z].d) continue;
            hist[z] = {hist[x].d + 1, x, a};
            assert(tail < states);
            queue_data[tail++] = z;
        }
    }
    for (int t = 0; t < tail; t++) hist[queue_data[t]].d = 0;
    return {mode, choices};
}

// 二型で a,b の番号だけ交換できる。外側の三つの印も付け直す。
bool exceptional(const Case& p) {
    if (extended || k != 4 || width != 2 || p.seed != 6 || p.ports != 1 ||
        !p.exits.empty()) return false;
    for (int a : {1, 2}) {
        int j = 3 - a;
        int need = edge(0, a) | edge(a, j) | edge(a, 3);
        if (p.labels == vector<int>{bit(j), 8, 8} &&
            (p.graph == (need | edge(0, j)) || p.graph == (need | edge(0, 3))))
            return true;
    }
    return false;
}

int classify(const Case& p) {
    auto [mode, choices] = search(p);
    if (mode == FILL || mode == GIVE) return mode;
    for (int v = choices; v; v ^= low(v))
        if (search(p, id(v)).mode == FILL) return SHIFT;
    assert(exceptional(p));
    return EXCEPTION;
}

int main() {
    for (bool variant : {false, true}) {
        extended = variant;
        for (k = 3 + extended; k <= 5 + extended; k++)
            for (width = 2; width >= 1; width--) {
                full = bit(k) - 1;
                b = 7 - width;
                enumerate();
                array<int, 5> counts{};
                for (auto& p : cases) counts[classify(p)]++;
                cout << (extended ? "join " : "base ") << k << " " << width
                     << " " << raw << " " << cases.size();
                for (int i = 1; i <= 4; i++) cout << " " << counts[i];
                cout << endl;
            }
    }
}
