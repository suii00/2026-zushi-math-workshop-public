// 根付き木の正の流入緩和を、駒の原規則と比較する。外部入力なし。
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>

using namespace std;

constexpr int limit = 15;
int adj[limit], n, full;
bool independent[1 << limit];

int low(int mask) { return mask & -mask; }
int first(int mask) { return countr_zero(static_cast<unsigned>(mask)); }

void edge(int i, int j) {
    assert(i != j && 0 <= i && i < limit && 0 <= j && j < limit);
    adj[i] |= 1 << j;
    adj[j] |= 1 << i;
}

void prepare() {
    assert(1 <= n && n <= limit);
    full = (1 << n) - 1;
    independent[0] = true;
    for (int s = 1; s <= full; s++)
        independent[s] = independent[s ^ low(s)] && !(s & adj[first(s)]);
}

// 根は番号0。占有駒の集合を頂点とし、O,C,D,U,L を直接生成する。
// in_branch なら番号0を除き番号1を根にして m または D 禁止版を求める。
int exact(bool in_branch = false, bool ban_d = false) {
    const int board = full ^ int(in_branch);
    const int root = in_branch ? 2 : 1;
    const int neighbors = adj[first(root)] & board;
    vector<vector<int>> todo(n + 2);
    vector<int> dist(full + 1, n + 2);
    auto relax = [&](int s, int price) {
        if (price >= dist[s]) return;
        dist[s] = price;
        todo[price].push_back(s);
    };
    relax(board, 0);
    for (int d = 0; d < n; d++) {
        while (!todo[d].empty()) {
            int s = todo[d].back();
            todo[d].pop_back();
            if (dist[s] != d) continue;
            if (independent[s]) return d;
            for (int m = s; m; m ^= low(m)) {
                int adj_m = adj[first(m)] & board;
                for (int i = adj_m & s; i; i ^= low(i))
                    for (int j = adj_m & ~s; j; j ^= low(j))
                        relax(s ^ low(i) ^ low(m) ^ low(j), d + 1);
            }
            if (!(s & root)) {
                relax(s | root, d);
            } else {
                if (!ban_d) relax(s ^ root, d + int(in_branch));
                for (int p = neighbors; p; p ^= low(p)) {
                    int cost = in_branch ? 1 : ((s & low(p)) ? 2 : 0);
                    relax(s ^ root ^ low(p), d + cost);
                }
            }
        }
    }
    assert(false);
    return -1;
}

// 一点4ビットの非負整数。短い手順だけ調べるので繰り上がりはない。
uint64_t unit(int v) { return uint64_t(1) << (4 * v); }

int relaxed(int bound) {
    assert(0 <= bound && bound < 16);
    const int p = adj[0];
    vector<pair<uint64_t, uint64_t>> moves;
    for (int i = 1; i < n; i++) {
        int around = adj[i] & ~1;
        if ((1 << i) & p) {
            for (int w = around; w; w ^= low(w))
                moves.emplace_back(0, unit(i) + unit(first(w)));
            for (int u = (around | p) & ~(1 << i); u; u ^= low(u))
                moves.emplace_back(15 * unit(first(u)), unit(i));
        }
        for (int u = around; u; u ^= low(u))
            for (int w = around ^ low(u); w; w ^= low(w))
                moves.emplace_back(15 * unit(first(u)), unit(i) + unit(first(w)));
    }

    unordered_set<uint64_t> seen = {0};
    vector<uint64_t> layer = {0};
    for (int d = 0; d < bound; d++) {
        vector<uint64_t> next;
        for (uint64_t x : layer) {
            int empty = 0, over = 0;
            for (int i = 1; i < n; i++) {
                int k = (x >> (4 * i)) & 15;
                if (!k) empty |= 1 << i;
                if (!(p & (1 << i))) over += max(k - 1, 0);
            }
            if (over == 0 && independent[empty]) return d;
            if (d + 1 >= bound || d + over >= bound) continue;
            for (auto [input, output] : moves) {
                if (input && !(x & input)) continue;
                uint64_t y = x - input / 15 + output;
                if (seen.insert(y).second) next.push_back(y);
            }
        }
        layer.swap(next);
    }
    return bound;
}

// 各頂点で子の符号を整列してから両側に括弧を付ける。
string encode(int i, int parent) {
    vector<string> children;
    for (int v = adj[i] & ~parent; v; v ^= low(v))
        children.push_back(encode(first(v), 1 << i));
    sort(children.begin(), children.end());
    string s = "(";
    for (auto& c : children) s += c;
    return s + ")";
}

void decode(const string& word) {
    fill(adj, adj + limit, 0);
    int k = 0;
    vector<int> stack;
    for (char c : word) {
        if (c == ')') {
            assert(!stack.empty());
            stack.pop_back();
        } else {
            if (!stack.empty()) edge(stack.back(), k);
            stack.push_back(k++);
        }
    }
    assert(k == n && stack.empty());
}

set<string> extend(const set<string>& source) {
    set<string> result;
    for (auto& s : source) {
        decode(s);
        for (int i = 0; i < n; i++) {
            edge(i, n);
            result.insert(encode(0, 0));
            adj[i] ^= 1 << n;
            adj[n] = 0;
        }
    }
    return result;
}

void build(int k, int a, int b, int c) {
    // 道の先端 v、両側の中心 A,B、A の子 C と、三点の葉の枚数。
    fill(adj, adj + limit, 0);
    int v = 2 * k + 1, A = v + 1, B = A + 1, C = B + 1;
    n = C + 1;
    for (int i = 0; i < v; i++) edge(i, i + 1);
    edge(v, A);
    edge(v, B);
    edge(A, C);
    for (int j = 0; j < a; j++) edge(A, n++);
    for (int j = 0; j < b; j++) edge(B, n++);
    for (int j = 0; j < c; j++) edge(C, n++);
}

int main() {
    set<string> trees = {"()"}, failures;
    for (n = 1; n <= 12; n++) {
        int gaps = 0;
        for (auto& s : trees) {
            decode(s);
            prepare();
            int a = exact();
            int q = relaxed(a);
            if (q < a) {
                gaps++;
                failures.insert(s);
                assert(n == 12 && q == 5 && a == 6);
            }
        }
        cout << n << " " << trees.size() << " " << gaps << '\n';
        if (n < 12) trees = extend(trees);
    }

    build(2, 1, 1, 1);
    assert(failures.erase(encode(0, 0)) == 1);
    build(2, 1, 2, 0);
    assert(failures.erase(encode(0, 0)) == 1 && failures.empty());

    int checked = 0;
    for (int k : {1, 2, 3}) for (int a : {0, 1}) for (int b : {1, 2}) for (int c : {0, 1}) {
        build(k, a, b, c);
        prepare();
        int expected = k + 3 + (k >= 2 && a > 0 && (b >= 2 || c > 0));
        assert(exact() == expected && relaxed(expected) == k + 3);
        assert(exact(true) == expected && exact(true, true) == expected);
        checked++;
    }
    cout << "branches " << checked << '\n';
}
