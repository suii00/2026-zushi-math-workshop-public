// 問題13　満杯からの 0–1 最短路と、終点からの逆向き最短路を独立に照合。
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <deque>
#include <iostream>
#include <queue>
#include <vector>

#ifdef NDEBUG
#error "Assertions are required."
#endif

namespace {
using M = std::uint32_t;
using Cost = std::array<int, 3>;
constexpr int inf = 100000000;
constexpr M bit(int i) { return M{1} << i; }
constexpr M low(M p) { return p & -p; }
constexpr int idx(M p) { return std::countr_zero(p); }

struct Graph {
    int n;
    M full;
    std::vector<M> adj;
    explicit Graph(int k): n(k), full(bit(k) - 1), adj(k) {}
    void edge(int i, int j) {
        assert(0 <= i && i < n && 0 <= j && j < n && i != j);
        adj[i] |= bit(j);
        adj[j] |= bit(i);
    }
    bool connected() const {
        M p = 1;
        for (M q = 1; q; ) {
            M extra = adj[idx(q)] & ~p;
            q = (q - low(q)) | extra;
            p |= extra;
        }
        return p == full;
    }
    bool terminal(M p) const {
        for (M a = p; a; a -= low(a))
            if (adj[idx(a)] & p) return false;
        return true;
    }
    int alpha() const {
        int best = 0;
        for (M p = 0; p <= full; ++p)
            if (terminal(p)) best = std::max(best, std::popcount(p));
        return best;
    }

    // 占有点をビットとし、各状態で跳べる中点と両端を列挙。
    std::pair<int, int> forward(bool allow_d) const {
        int first = inf, empty = inf;
        std::vector<int> dist(full + 1, inf);
        std::deque<M> q{full};
        dist[full] = 0;
        while (!q.empty()) {
            M p = q.front();
            q.pop_front();
            int h = dist[p];
            if (terminal(p)) {
                first = std::min(first, h);
                if (!(p & 1)) empty = std::min(empty, h);
            }
            auto pay = [&](M s) {
                if (dist[s] > h + 1) {
                    dist[s] = h + 1;
                    q.push_back(s);
                }
            };
            for (M t = p; t; t -= low(t)) {
                M a = adj[idx(t)];
                for (M u = p & a; u; u -= low(u))
                    for (M v = ~p & a; v; v -= low(v))
                        pay(p ^ low(u) ^ low(t) ^ low(v));
            }
            if (p & 1) {
                if (allow_d) pay(p - 1);
                for (M a = adj[0]; a; a -= low(a))
                    pay((p - 1) ^ low(a));   // U または L
            } else if (dist[p | 1] > h) {
                dist[p | 1] = h;
                q.push_front(p | 1);        // C
            }
        }
        return {first, empty};
    }

    // 目標の穴集合は頂点被覆。操作を反転し、被覆から穴なしまで
    // 移動する。手の判定と終点判定は上の関数を用いずに作る。
    int reverse(bool allow_d, bool force_empty) const {
        std::vector<std::pair<M, M>> moves;
        std::vector<M> pairs;
        for (int i = 0; i < n; ++i) {
            if (adj[0] & bit(i)) {
                moves.emplace_back(1 | bit(i), 0);  // U の逆
                moves.emplace_back(1, bit(i));      // L の逆
            }
            for (int j = 0; j < n; ++j) {
                if (!(adj[i] & bit(j))) continue;
                if (i < j) pairs.push_back(bit(i) | bit(j));
                for (int k = 0; k < n; ++k)
                    if (i != k && (adj[j] & bit(k)))
                        moves.emplace_back(bit(i) | bit(j), bit(k));
            }
        }
        if (allow_d) moves.emplace_back(1, 0);
        using Item = std::pair<int, M>;
        std::priority_queue<Item, std::vector<Item>, std::greater<Item>> q;
        std::vector<int> dist(full + 1, inf);
        auto put = [&](M p, int h) {
            if (h < dist[p]) {
                dist[p] = h;
                q.emplace(h, p);
            }
        };
        for (M s = 0; s <= full; ++s) {
            if (force_empty && !(s & 1)) continue;
            if (std::all_of(pairs.begin(), pairs.end(), [=](M e){return s & e;}))
                put(s, 0);
        }
        while (!q.empty()) {
            auto [h, p] = q.top();
            q.pop();
            if (h != dist[p]) continue;
            if (p == 0) return h;
            if (!(p & 1)) put(p | 1, h); // C の逆
            for (auto [from, to]: moves)
                if ((p & (from | to)) == from) put((p ^ from) | to, h + 1);
        }
        return inf;
    }
    Cost check() const {
        auto [m, empty] = forward(true);
        auto [mm, b] = forward(false);
        assert(m == reverse(true, false));
        assert(mm == reverse(false, false));
        assert(b == reverse(false, true));
        assert(m <= mm && mm <= m + 1 && mm <= b && b <= mm + 2);
        assert(m <= empty && empty <= m + 1 && b < inf);
        return {m, mm, b};
    }
};

void small(int n) {
    int cnt = 0, ties = 0, above = 0;
    std::array<int, 8> hist{};
    for (M s = 0; s < bit(n * (n - 1) / 2); ++s) {
        Graph g(n);
        int pos = 0;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < i; ++j)
                if (s & bit(pos++)) g.edge(j, i);
        if (!g.connected()) continue;
        ++cnt;
        auto [m, mm, b] = g.check();
        int tau = n - g.alpha();
        assert(5 * (m - tau) <= n);
        ties += 5 * (m - tau) == n;
        above += 5 * (b - tau) > n;
        ++hist[4 * (mm - m) + b - m];
    }
    std::cout << "all " << n << ' ' << cnt << ' ' << ties << ' ' << above;
    for (auto v: hist) std::cout << ' ' << v;
    std::cout << std::endl;
}

void square(int k) {
    Graph g(5 * k + 1);
    for (int i = 1; i < g.n; i += 5) {
        g.edge(0, i);
        for (int j = 0; j < 4; ++j) g.edge(i + j, i + j + 1);
        g.edge(i + 1, i + 4);
    }
    auto [m, mm, b] = g.check();
    int tau = g.n - g.alpha();
    assert(m == 3 * k && mm == m && b == m && tau == 2 * k + 1);
    std::cout << "square " << k << ' ' << m << ' ' << mm << ' '
              << b << ' ' << tau << std::endl;
}

void tree(int n, int extra) {
    assert(n == 8 || n == 11);
    Graph g(n + extra);
    if (n == 8) {
        for (int i = 0; i < 5; ++i) g.edge(i, i + 1);
        g.edge(4, 6);
        g.edge(3, 7);
    } else {
        for (int i = 0; i < 7; ++i) g.edge(i, i + 1);
        g.edge(6, 8);
        g.edge(5, 9);
        g.edge(1, 10);
    }
    for (int i = n; i < g.n; ++i) g.edge(1, i);
    auto [m, mm, b] = g.check();
    int tau = g.n - g.alpha();
    if (n == 8) assert(m == 3 && mm == 4 && b == 5 && tau == 3);
    else assert(m == 4 && mm == 5 && b == 7 && tau == 4);
    std::cout << "tree " << n << ' ' << extra << ' ' << m << ' '
              << mm << ' ' << b << ' ' << tau << std::endl;
}
}

int main() {
    for (int n = 2; n <= 6; ++n) small(n);
    for (int k = 1; k <= 3; ++k) square(k);
    tree(8, 0);
    for (int k = 0; k <= 5; ++k) tree(11, k);
}
