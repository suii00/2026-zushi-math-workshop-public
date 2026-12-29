// 根付き単純連結盤の同型類を列挙し、独立数を保つ辺追加を検査する。
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <deque>
#include <iostream>
#include <set>
#include <utility>

using namespace std;
using Graph = array<unsigned, 8>;

int bit(int i) { return 1 << i; }

void add(Graph& g, int i, int j) {
    g[i] |= bit(j);
    g[j] |= bit(i);
}

// 根は番号 0 に固定し、それ以外を次数、根に隣接するかの順に並べる。
Graph canonical(const Graph& g, int n) {
    array<int, 8> key{}, order{};
    for (int i = 1; i < n; ++i) {
        key[i] = 2 * popcount(g[i]) + (g[i] & 1);
        order[i] = i;
    }
    sort(order.begin() + 1, order.begin() + n, [&](int i, int j) {
        return pair(key[i], i) < pair(key[j], j);
    });
    Graph best{};
    best.fill(256);
    for (;;) {
        Graph a{};
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < i; ++j)
                if (g[order[i]] & bit(order[j])) add(a, i, j);
        best = min(a, best);
        int l = 1;
        while (l < n) {
            int r = l + 1;
            while (r < n && key[order[l]] == key[order[r]]) ++r;
            if (next_permutation(order.begin() + l, order.begin() + r)) break;
            l = r;
        }
        if (l == n) return best;
    }
}

bool independent(const Graph& g, unsigned s) {
    for (unsigned i = s; i; i &= i - 1)
        if (g[countr_zero(i)] & s) return false;
    return true;
}

int alpha(const Graph& g, int n) {
    int best = 0;
    for (unsigned s = 1; s < (1U << n); ++s)
        if (popcount(s) > best && independent(g, s)) best = popcount(s);
    return best;
}

// C だけ無料の 0–1 幅優先探索。最適な終点を一つ返す。
pair<int, unsigned> solve(const Graph& g, int n) {
    unsigned full = (1U << n) - 1;
    array<int, 256> dist;
    dist.fill(256);
    dist[full] = 0;
    deque<pair<int, unsigned>> todo{{0, full}};
    while (!todo.empty()) {
        auto [h, s] = todo.front();
        todo.pop_front();
        if (h != dist[s]) continue;
        if (independent(g, s)) return {h, s};
        auto push = [&](unsigned t, int c) {
            if (h + c >= dist[t]) return;
            dist[t] = h + c;
            if (c) todo.emplace_back(h + c, t);
            else todo.emplace_front(h, t);
        };
        if (s & 1) {
            push(s ^ 1, 1); // D
            for (unsigned v = g[0]; v; v &= v - 1)
                push(s ^ 1 ^ (v & -v), 1); // U または L
        } else push(s | 1, 0); // C
        for (unsigned mid = s; mid; mid &= mid - 1) {
            unsigned adj = g[countr_zero(mid)];
            for (unsigned a = adj & s; a; a &= a - 1)
                for (unsigned b = adj & ~s; b; b &= b - 1)
                    push(s ^ (mid & -mid) ^ (a & -a) ^ (b & -b), 1);
        }
    }
    assert(false);
    return {-1, 0};
}

int main() {
    set<Graph> graphs{Graph{}};
    for (int n = 1; n <= 8; ++n) {
        if (n > 1) {
            set<Graph> next;
            for (const Graph& g : graphs) {
                for (int mask = 1; mask < bit(n - 1); ++mask) {
                    Graph a = g;
                    for (int i = 0; i < n - 1; ++i)
                        if (mask & bit(i)) add(a, i, n - 1);
                    next.insert(canonical(a, n));
                }
            }
            graphs.swap(next);
        }
        int tested = 0, jump = 0;
        for (const Graph& g : graphs) {
            auto [m, pegs] = solve(g, n);
            for (int i = 0; i < n; ++i) if (pegs & bit(i))
                for (int j = 0; j < i; ++j) if (pegs & bit(j)) {
                    ++tested;
                    Graph a = g;
                    add(a, i, j);
                    int change = solve(a, n).first - m;
                    assert(change <= 2);
                    if (change == 2) {
                        ++jump;
                        assert(alpha(g, n) == 1 + alpha(a, n));
                    }
                }
        }
        cout << n << " " << graphs.size() << " " << tested << " " << jump << "\n";
    }
}
