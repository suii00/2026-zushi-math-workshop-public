#include <algorithm>
#include <array>
#include <bit>
#include <stdexcept>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
using namespace std;

constexpr int n = 12, full = (1 << n) - 1;
using Graph = array<int, n>;

void link(Graph &g, int i, int j) {
    g[i] |= 1 << j;
    g[j] |= 1 << i;
}

Graph parse(const string &s) {
    Graph g{};
    vector<int> stack;
    int i = 0;
    for (char c : s) {
        if (c == '(') {
            if (!stack.empty()) link(g, stack.back(), i);
            stack.push_back(i++);
        } else {
            stack.pop_back();
        }
    }
    if (i != n || !stack.empty()) throw logic_error("invalid tree");
    return g;
}

// Vertices are represented by pairs of parentheses. Enumerating the
// multiset of children in nondecreasing index order gives one rooted
// tree of each type. Only trees with smaller order are children.
void enumerate(vector<string> &trees, size_t limit, size_t start,
               int remaining, const string &built) {
    if (!remaining) {
        trees.push_back("(" + built + ")");
        return;
    }
    for (size_t i = start; i < limit; i++) {
        int size = trees[i].size()/2;
        if (size > remaining) break;
        enumerate(trees, limit, i, remaining-size, built+trees[i]);
    }
}

// F fills the root from outside. S uses an external peg to jump
// over the root onto a free neighbor of the root.
enum Word { blank, S, F, SS, FS, total };

struct Search {
    array<int, full+1> possible{};
    vector<int> independent;
    vector<int> terminal;
    Search(const Graph &g) {
        vector<pair<int, int>> moves;
        for (int a = 0; a < n; a++) {
            for (int b = 0; b < n; b++) if (g[a] >> b & 1)
                for (int c = 0; c < n; c++) if (a != c && (g[b] >> c & 1))
                    moves.emplace_back((1 << a) | (1 << b), 1 << c);
        }
        array<vector<int>, total> byWord;
        auto push = [&](int pos, int w) {
            if (!(possible[pos] >> w & 1)) {
                possible[pos] |= 1 << w;
                byWord[w].push_back(pos);
            }
        };
        for (int i = 0; i < n; i++) push(full ^ (1 << i), blank);
        // Internal jumps do not change the word. Appending a letter
        // always goes to a strictly later bucket.
        for (int w = 0; w < total; w++) {
            for (size_t k = 0; k < byWord[w].size(); k++) {
                int pos = byWord[w][k];
                for (auto [u, v] : moves)
                    if ((pos & u) == u && !(pos & v)) push(pos ^ u ^ v, w);
                if (pos & 1) {
                    if (w == SS || w == FS) continue;
                    int next = w == blank ? S : w == S ? SS : FS;
                    for (int a = 1; a < n; a++)
                        if ((g[0] >> a & 1) && !(pos >> a & 1))
                            push(pos ^ 1 ^ (1 << a), next);
                } else if (w == blank) {
                    push(pos ^ 1, F);
                }
            }
        }
        for (int pos = 0; pos <= full; pos++) {
            bool valid = true;
            for (int x = pos; x; x &= x-1)
                if (g[countr_zero((unsigned)x)] & pos) { valid = false; break; }
            if (!valid) continue;
            independent.push_back(pos);
            if (possible[pos] & ~1) terminal.push_back(pos);
        }
    }
};

long long calls, starts, extra, failures;
string shape;
vector<pair<int, int>> added;
int pc(int s) { return popcount((unsigned)s); }

// Prove that every supergraph in which m is independent has a valid play.
// Choose a reachable independent set pos in g. The play still works if
// pos remains independent. Otherwise some new edge lies inside pos,
// with at least one endpoint outside m. Recurse for each such edge.
bool verify(const Graph &g, int m, const Search &search) {
    calls++;
    vector<pair<int, int>> choice;
    for (int pos : search.terminal) {
        int slack = pc(pos)+1-pc(m);
        if (slack < 0) continue;
        int w = search.possible[pos];
        bool ok = !(pos & 1) && (w & ((1 << S)|(1 << F)|(1 << SS)));
        if ((m & 1) || slack > 0)
            ok |= (w & ((1 << F)|(1 << SS)|(1 << FS))) != 0;
        if (!ok) continue;
        if (!(pos & ~m)) return true;
        vector<pair<int, int>> edges;
        for (int i = 0; i < n; i++) if (pos >> i & 1)
            for (int j = 0; j < i; j++) if ((pos >> j & 1) && (!(m >> i & 1) || !(m >> j & 1)))
                edges.emplace_back(i, j);
        if (edges.empty()) return true;
        if (choice.empty() || edges.size() < choice.size()) choice = edges;
    }
    if (choice.empty()) {
        if (failures++ < 6) {
            cerr << "failed " << shape << " " << m;
            for (auto [u,v] : added) cerr << " " << u << "-" << v;
            cerr << "\n";
        }
        return false;
    }
    if (added.empty()) extra++;
    for (auto [a,b] : choice) {
        auto h = g;
        link(h, a, b);
        added.emplace_back(a,b);
        bool ok = verify(h,m,Search(h));
        added.pop_back();
        if (!ok) return false;
    }
    return true;
}

int main() {
    vector<string> trees;
    for (int i = 1; i <= n; i++) enumerate(trees, trees.size(), 0, i-1, "");
    int count = 0;
    for (auto &t : trees) if (t.size() == 2*n) {
        count++;
        shape = t;
        Graph g = parse(t);
        int leaves = 0;
        for (int i = 1; i < n; i++) if (pc(g[i]) == 1) leaves |= 1 << i;
        Search search(g);
        for (int m : search.independent) if ((m & leaves) == leaves) {
            starts++;
            verify(g,m,search);
        }
    }
    cout << "rooted trees " << count << ", targets " << starts
         << ", branching " << extra << ", calls " << calls << ", failures " << failures << "\n";
    return failures != 0 || count != 4766 || starts != 34821;
}
