// Problem 13, one-position saving for heads of order 13 and 14.
// Compile with clang++ -std=c++20 -O3 -Wall -Wextra -Werror.
#include <array>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;

int pc(int mask) { return popcount(static_cast<unsigned>(mask)); }
int low(int mask) { return countr_zero(static_cast<unsigned>(mask)); }
void ensure(bool ok) { if (!ok) throw logic_error("failed check"); }

using Graph = array<int,14>;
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
        } else stack.pop_back();
    }
    ensure(i == 13 && stack.empty());
    return g;
}

void enumerate(vector<string> &trees, size_t limit, size_t start,
               int remaining, const string &built) {
    if (remaining == 0) {
        trees.push_back("(" + built + ")");
        return;
    }
    for (size_t i = start; i < limit; i++) {
        int size = trees[i].size()/2;
        if (size > remaining) break;
        enumerate(trees, limit, i, remaining-size, built+trees[i]);
    }
}

// Two exceptional rooted graphs. Vertex 0 is the root after adding
// n-12 or n-11 new vertices on the path towards the supply.
Graph canonical(int n, bool squares) {
    Graph g{};
    int a = n - (squares ? 11 : 12);
    for (int i = 1; i <= a; i++) link(g, i-1, i);
    if (squares) {
        for (int j : {a+1,a+6}) {
            link(g, a, j);
            for (int i = 1; i <= 4; i++) link(g, j+i-1, j+i);
            link(g, j+1, j+4);
        }
    } else {
        // a = d, a+1 = x, a+2 = e. Three 3-edge arms.
        link(g,a,a+1);
        link(g,a+1,a+2);
        for (int j : {a+3,a+6,a+9}) {
            link(g, j == a+3 ? a : a+2, j);
            link(g, j, j+1);
            link(g, j+1, j+2);
        }
    }
    return g;
}

bool match(const Graph &g, const Graph &h, int n,
           array<int,14> &image, int i = 0, int used = 0) {
    if (i == n) return true;
    // map h onto g, preserving the root
    for (int j = 0; j < n; j++) {
        if ((i == 0 && j != 0) || (used >> j & 1) || pc(g[j]) != pc(h[i])) continue;
        bool ok = true;
        for (int k = 0; k < i; k++) if (((h[i] >> k) ^ (g[j] >> image[k])) & 1) {
            ok = false;
            break;
        }
        if (!ok) continue;
        image[i] = j;
        if (match(g,h,n,image,i+1,used | (1 << j))) return true;
    }
    return false;
}

enum Word { blank, S, F, SS, FS, SF, FF, SSS, total };
constexpr int bit(Word w) { return 1 << w; }

template<int n> struct Search {
    static constexpr int full = (1 << n) - 1;
    array<int,full+1> possible{};
    vector<int> independent;
    vector<int> terminal;
    Search(const Graph &g) {
        vector<pair<int,int>> moves;
        for (int i = 0; i < n; i++) {
            for (int x = g[i]; x; x &= x-1)
                for (int y = g[i] ^ (x & -x); y; y &= y-1)
                    moves.emplace_back((1 << i) | (x & -x), y & -y);
        }
        array<vector<int>,total> byWord;
        auto push = [&](int pos, Word w) {
            if (!(possible[pos] & bit(w))) {
                possible[pos] |= bit(w);
                byWord[w].push_back(pos);
            }
        };
        for (int i = 0; i < n; i++) push(full ^ (1 << i), blank);
        for (int w = 0; w < total; w++) {
            for (size_t k = 0; k < byWord[w].size(); k++) {
                int pos = byWord[w][k];
                for (auto [u,v] : moves) {
                    if ((pos & u) == u && !(pos & v)) push(pos ^ u ^ v, Word(w));
                }
                if (pos & 1) {
                    if (w > SS) continue;
                    Word next = w == blank ? S : w == S ? SS : w == F ? FS : SSS;
                    for (int x = g[0] & ~pos; x; x &= x-1) push(pos ^ 1 ^ (x & -x), next);
                } else if (w <= F) {
                    push(pos ^ 1, w == blank ? F : w == S ? SF : FF);
                }
            }
        }
        for (int pos = 0; pos <= full; pos++) {
            bool ok = true;
            for (int x = pos; x; x &= x-1)
                if (g[low(x)] & pos) { ok = false; break; }
            if (!ok) continue;
            independent.push_back(pos);
            if (possible[pos] & ~bit(blank)) terminal.push_back(pos);
        }
    }
};

// level 0 = the 12-vertex prices, level 1 = one Fibonacci index higher.
bool valid(int level, int m, int pos, int words) {
    if (pc(pos)+1 < pc(m)) return false;
    int odd = bit(S) | bit(F) | bit(SS);
    int even = bit(F) | bit(SS) | bit(FS);
    if (level == 1) {
        odd |= bit(FS) | bit(SF);
        even |= bit(SF) | bit(FF) | bit(SSS);
    }
    return (!(pos & 1) && (words & odd)) ||
           (pc(pos) >= pc(m)-(m & 1) && (words & even));
}

bool subset(const Search<13> &search, int m) {
    if (valid(1,m,m,search.possible[m])) return true;
    for (int x = m; x; x &= x-1) {
        int pos = m ^ (x & -x);
        if (valid(1,m,pos,search.possible[pos])) return true;
    }
    return false;
}

// Include t_1 in the head. Only S and F in the words SS or FS are used.
bool extended(const Graph &g, int m) {
    if (!(m & 1)) return false;
    Graph h{};
    for (int i = 0; i < 13; i++) h[i+1] = g[i] << 1;
    link(h,0,1);
    Search<14> search(h);
    for (int pos : search.terminal) {
        if (!(pos & 1) && pc(pos) >= pc(m)-1 &&
            (search.possible[pos] & (bit(SS) | bit(FS)))) return true;
    }
    return false;
}

struct Counts {
    int targets = 0, calls = 0, extensions = 0, six = 0, squares = 0;
    void report(int n) const {
        cout << n << " vertices: " << targets << " targets, " << calls
             << " calls, " << extensions << " extensions, "
             << six << " Six, " << squares << " TwoSquares\n";
    }
};

template<int n>
void special(const Graph &g, int m, const Search<n> &search, Counts &c) {
    if constexpr (n == 13) {
        if (extended(g,m)) { c.extensions++; return; }
    }
    array<int,14> image{};
    if (match(g,canonical(n,false),n,image)) {
        c.six++;
        ensure(pc(m) == 8 && (m & 1) == (n == 13));
    } else {
        ensure(match(g,canonical(n,true),n,image));
        c.squares++;
        ensure(pc(m) == n-6 && (m & 1) == (n == 14));
    }
    // Opposite parity of the usable path: one fewer peg is allowed
    // in the head for the indicated terminal parity.
    for (int pos : search.terminal) {
        if (m & 1) {
            if (!(pos & 1) && pc(pos) >= pc(m)-2 &&
                (search.possible[pos] & (bit(S) | bit(F)))) return;
        } else if (pc(pos) >= pc(m)-1 &&
                   (search.possible[pos] & (n == 13 ? bit(F) : bit(SF)))) return;
    }
    ensure(false);
}

// If the chosen terminal is blocked, recurse over the possible blocking
// edges. At a special graph, recurse over ALL possible additional edges.
template<int n>
void verify(const Graph &g, int m, const Search<n> &search, Counts &c) {
    c.calls++;
    vector<pair<int,int>> choice;
    for (int pos : search.terminal) {
        if (!valid(n-13,m,pos,search.possible[pos])) continue;
        if (!(pos & ~m)) return;
        vector<pair<int,int>> edges;
        for (int i = 0; i < n; i++) if (pos >> i & 1)
            for (int j = 0; j < i; j++) if ((pos >> j & 1) &&
                (!(m >> i & 1) || !(m >> j & 1))) edges.emplace_back(i,j);
        if (edges.empty()) return;
        if (choice.empty() || edges.size() < choice.size()) choice = edges;
    }
    if (choice.empty()) {
        special(g,m,search,c);
        for (int i = 0; i < n; i++) for (int j = 0; j < i; j++)
            if (!(g[i] >> j & 1) && (!(m >> i & 1) || !(m >> j & 1)))
                choice.emplace_back(i,j);
    }
    for (auto [i,j] : choice) {
        Graph h = g;
        link(h,i,j);
        verify(h,m,Search<n>(h),c);
    }
}

int main() {
    vector<string> trees;
    for (int i = 1; i <= 13; i++) enumerate(trees,trees.size(),0,i-1,"");
    Counts a, b;
    int count = 0, pruned = 0, retries = 0;
    for (const string &t : trees) if (t.size() == 26) {
        count++;
        Graph g = parse(t);
        int leaves = 0;
        for (int i = 1; i < 13; i++) if (pc(g[i]) == 1) leaves |= 1 << i;
        Search<13> search(g);
        for (int m : search.independent) {
            if (!(leaves & ~m)) {
                a.targets++;
                verify(g,m,search,a);
            }
            if (pc(leaves & ~m) > 1) continue;
            pruned++;
            if (subset(search,m)) continue;
            retries++;
            // Put back the selected leaf. All unselected leaves in the
            // pruned tree must cease to be leaves at this step.
            for (int i = 0; i < 13; i++) if (!(m >> i & 1) && !(leaves & ~m & ~(1 << i))) {
                Graph h = g;
                link(h,i,13);
                b.targets++;
                verify(h,m | (1 << 13),Search<14>(h),b);
            }
        }
    }
    cout << "trees " << count << ", prunings " << pruned << ", retries " << retries << "\n";
    a.report(13);
    b.report(14);
    ensure(count == 12486 && pruned == 803423 && retries == 2428);
    ensure(a.targets == 108955 && a.calls == 116938 && a.extensions == 7);
    ensure(b.targets == 4100 && b.calls == 19046 && b.extensions == 0);
    ensure(a.six == 1 && a.squares == 1 && b.six == 2 && b.squares == 1);
}
