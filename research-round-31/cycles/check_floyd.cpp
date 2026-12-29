// Problem 13. All boundary prefixes of length at most three, with terminal bits.
// c++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic check_floyd.cpp -o check_floyd
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error "Assertions are required"
#endif

namespace {
using std::array;
using std::min;
using std::vector;
constexpr int words = 1 + 4 + 16 + 64, states = 2 * words;
constexpr int masks = 1 << 9, inf = 100000000;
using Matrix = array<array<int, states>, states>;
using Cost = array<Matrix, 3>;

struct Action {
    int bits, need, left, right, cost;
};

int append(int w, int letter) {
    return letter < 0 || 4 * w + 4 >= words ? w : 4 * w + 1 + letter;
}

void make_table(int root, Cost& table) {
    bool edge[9][9] = {};
    for (auto walk : {"3210", "0456785"}) {
        for (int i = 1; walk[i]; ++i) {
            int a = walk[i] - '0', b = walk[i - 1] - '0';
            edge[a][b] = edge[b][a] = true;
        }
    }
    vector<Action> actions;
    auto put = [&](int remove, int add, int l, int r, int cost) {
        assert(!(remove & add));
        actions.push_back({remove | add, remove, l, r, cost});
    };
    for (int i = 0; i < 9; ++i)
        for (int j = 0; j < 9; ++j)
            for (int k = 0; k < 9; ++k)
                if (edge[i][j] && edge[j][k] && i != k)
                    put((1 << i) | (1 << j), 1 << k, -1, -1, 2);
    for (int a : {0, 3}) {
        // D,L,C,U numbered 0,1,2,3. Applying J is flipping the low bit.
        auto cut = [&](int remove, int add, int t) {
            put(remove, add, a == 0 ? t : -1, a == 3 ? (t ^ 1) : -1, 1);
        };
        int b = 1 << a;
        cut(b, 0, 0);
        cut(0, b, 2);
        for (int j = 0; j < 9; ++j) if (edge[a][j]) {
            cut(b, 1 << j, 1);
            cut(b | (1 << j), 0, 3);
        }
        if (a == root) {
            cut(b, 0, 1);
            cut(b, 0, 3);
        }
    }
    if (root >= 0) {
        int b = 1 << root;
        put(b, 0, -1, -1, 2);
        put(0, b, -1, -1, 0);
        for (int j = 0; j < 9; ++j) if (edge[root][j]) {
            put(b, 1 << j, -1, -1, 2);
            put(b | (1 << j), 0, -1, -1, 2);
        }
    }
    array<vector<Action>, masks> legal;
    array<bool, masks> independent;
    for (int p = 0; p < masks; ++p) {
        for (Action e : actions)
            if ((e.bits & p) == e.need) legal[p].push_back(e);
        independent[p] = true;
        for (int a = 0; a < 9; ++a)
            for (int b = 0; b < 9; ++b)
                if (edge[a][b] && (p >> a & 1) && (p >> b & 1)) independent[p] = false;
    }
    for (auto& m : table) for (auto& row : m) row.fill(inf);
    vector<int> dist(words * words * masks, inf);
    array<vector<int>, 3> bucket;
    dist[masks - 1] = 0;
    bucket[0].push_back(masks - 1);
    int seen = 0, pending = 1;
    for (int d = 0; pending; ++d) {
        auto& todo = bucket[d % 3];
        while (!todo.empty()) {
            int q = todo.back();
            todo.pop_back();
            --pending;
            assert(dist[q] <= d);
            if (dist[q] < d) continue;
            ++seen;
            int p = q % masks, u = q / masks / words, v = q / masks % words;
            if (independent[p]) {
                for (int prev : {0, 1}) {
                    if (prev && (p & 1)) continue;
                    int l = u + prev * words, r = v + ((p >> 3) & 1) * words;
                    auto record = [&](int j, int c) {
                        table[j][l][r] = min(table[j][l][r], c);
                    };
                    if (!(p & (1 + 4 + 32 + 128))) record(0, d - 12);
                    record(1, d - 12 + 2 * ((p >> 2) & 1));
                    record(2, d - 11);
                }
            }
            for (auto e : legal[p]) {
                int k = (append(u, e.left) * words + append(v, e.right)) * masks + (p ^ e.bits);
                int next = d + e.cost;
                if (dist[k] > next) {
                    dist[k] = next;
                    bucket[next % 3].push_back(k);
                    ++pending;
                }
            }
        }
    }
    // Check the bound directly on every transition out of every reachable state.
    int checked = 0;
    for (int q = 0; q < words * words * masks; ++q) if (dist[q] < inf) {
        ++checked;
        int p = q % masks, u = q / masks / words, v = q / masks % words;
        for (auto e : legal[p]) {
            int k = (append(u, e.left) * words + append(v, e.right)) * masks + (p ^ e.bits);
            assert(dist[k] <= dist[q] + e.cost);
        }
    }
    assert(checked == seen && dist[masks - 1] == 0);
    std::cout << root << " " << seen;
}

void close(Matrix& d) {
    for (int i = 0; i < states; ++i) d[i][i] = min(d[i][i], 0);
    for (int k = 0; k < states; ++k) {
        assert(d[k][k] == 0);
        for (int u = 0; u < states; ++u) if (d[u][k] < inf)
            for (int v = 0; v < states; ++v) if (d[k][v] < inf)
                d[u][v] = min(d[u][v], d[u][k] + d[k][v]);
    }
    for (int i = 0; i < states; ++i) assert(d[i][i] == 0);
}
} // namespace

int main() {
    Cost ordinary, table;
    for (int root = -1; root < 9; ++root) {
        make_table(root, table);
        for (int j = 0; j < 3; ++j) {
            auto& d = ordinary[j];
            if (root == -1) {
                d = table[j];
                close(d);
            }
            int low = inf;
            for (int u = 0; u < states; ++u)
                for (int v = 0; v < states; ++v)
                    if (table[j][u][v] < inf && d[v][u] < inf)
                        low = min(low, table[j][u][v] + d[v][u]);
            int b = root >= 1 && root <= 4 ? 4 : 5;
            assert(low == (root < 0 ? 0 : j == 2 ? -b : -6));
            std::cout << " " << low;
        }
        std::cout << std::endl;
    }
}
