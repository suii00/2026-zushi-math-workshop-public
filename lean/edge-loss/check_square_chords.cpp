// Direct shortest paths without boundary tables. See SquareEquality.md.
#include <algorithm>
#include <bit>
#include <deque>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using Mask = unsigned;
using Graph = std::vector<Mask>;

void link(Graph &adj, int i, int j) {
    adj[i] |= 1u << j;
    adj[j] |= 1u << i;
}

Graph board(int blocks, bool top, bool second) {
    Graph adj(5 * blocks);
    for (int i = 0; i < blocks; ++i) {
        int v = 5*i;
        link(adj, v, v+1);
        link(adj, v+1, v+2);
        link(adj, v+1, v+3);
        link(adj, v+3, v+4);
        if (i == 0 ? top : (i != 1 || second)) link(adj, v+2, v+4);
    }
    link(adj, 4, 5);
    link(adj, 4, 10);
    if (blocks == 5) {
        link(adj, 9, 15);
        link(adj, 9, 20);
        link(adj, 4, 7);
    }
    return adj;
}

int solve(const Graph &adj) {
    const Mask full = (1u << adj.size()) - 1;
    std::vector<int> cost(full + 1, 1000);
    std::deque<Mask> todo{full};
    cost[full] = 0;
    int best = 1000;
    while (!todo.empty()) {
        Mask s = todo.front();
        todo.pop_front();
        int d = cost[s];
        if (d >= best) continue;
        auto relax = [&](Mask t, int extra) {
            if (cost[t] <= d + extra) return;
            cost[t] = d + extra;
            if (extra) todo.push_back(t);
            else todo.push_front(t);
        };
        bool independent = true;
        for (Mask bits = s; bits; bits &= bits-1) {
            Mask mid = bits & -bits;
            Mask neighbors = adj[std::countr_zero(mid)];
            if (neighbors & s) independent = false;
            for (Mask i = neighbors & s; i; i &= i-1)
                for (Mask j = neighbors & ~s; j; j &= j-1)
                    relax(s ^ mid ^ (i & -i) ^ (j & -j), 1);
        }
        if (independent) best = d;
        if (s & 1u) {
            relax(s ^ 1u, 1);
            // U if the other vertex is occupied, L otherwise.
            for (Mask i = adj[0]; i; i &= i-1) relax(s ^ 1u ^ (i & -i), 1);
        } else {
            relax(s ^ 1u, 0);
        }
    }
    return best;
}
} // namespace

int main() {
    for (bool top : {false, true}) {
        auto base = board(3, top, true);
        int tested = 0, preserved = 0;
        for (int i = 0; i < 15; ++i) for (int j = i+1; j < 15; ++j) {
            if (base[i] & (1u << j)) continue;
            // An edge inside the unique maximum set lowers alpha.
            auto chosen = [](int x) { return x%5 == 0 || x%5 == 2 || x%5 == 3; };
            if (chosen(i) && chosen(j)) continue;
            auto adj = base;
            link(adj, i, j);
            int m = solve(adj);
            if (i == 2 && j == 4 ? m != 9 : m >= 9)
                throw std::runtime_error("unexpected fifteen-vertex cost");
            ++tested;
            preserved += m == 9;
        }
        std::cout << "15 top " << top << " tested " << tested
                  << " preserved " << preserved << '\n';
    }
    for (bool top : {false, true}) for (bool second : {false, true}) {
        int m = solve(board(5, top, second));
        std::cout << "25 top " << top << " child " << second << " m " << m << '\n';
        if (m != (second ? 13 : 15))
            throw std::runtime_error("unexpected twenty-five-vertex cost");
    }
}
