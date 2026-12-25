// Problem 13. Two omissions and a saving of nine for a three-peg loss.
// Based on save_eight.cpp. See Save9.md for the reductions used here.
// C++20, no external data. A set bit is an occupied vertex.
// Every success is a sufficient condition. A failure of a restricted
// search is only a reason to try another construction.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;

namespace {
void require(bool ok) {
    if (!ok) throw logic_error("unverified case");
}

constexpr int pairCost = 233, unit = 144;
int power(int k) {
    require(0 <= k && k <= 10);
    int a = 0, b = 1;
    while (k--) { int next = a+b; b = a; a = next; }
    return a*pairCost + b*unit;
}
int lambda(int mask) { return mask & 1 ? pairCost : unit; }

// Test the order on differences x*phi+y exactly via 2*phi = 1+sqrt(5).
// The integer price is used both for searches and for sums of prices.
void verify_order() {
    for (int x = -160; x <= 160; ++x) for (int y = -160; y <= 160; ++y) {
        int a = x+2*y;
        bool le = x > 0 ? (a < 0 && 5*x*x <= a*a)
                         : (a <= 0 || a*a <= 5*x*x);
        require(le == (pairCost*x+unit*y <= 0));
    }
}

using Graph = vector<int>;
int bit(int i) { return 1 << i; }
int pc(int x) { return popcount(unsigned(x)); }
int ix(int x) { return countr_zero(unsigned(x)); }
void link(Graph& g, int i, int j) {
    require(i != j && !(g[i] & bit(j)));
    g[i] |= bit(j);
    g[j] |= bit(i);
}
Graph decode(const string& code) {
    Graph g;
    vector<int> path;
    for (char c : code) {
        if (c == '(') {
            int i = int(g.size());
            g.push_back(0);
            if (!path.empty()) link(g, i, path.back());
            path.push_back(i);
        } else path.pop_back();
    }
    return g;
}

// The children of a new root form a multiset of earlier, smaller trees.
vector<string> trees;
void generate(int limit, int first, int left, const string& built, bool allowLeaves = false) {
    if (!left) {
        trees.push_back("(" + built + ")");
        return;
    }
    for (int i = first; i < limit; ++i) {
        int size = int(trees[i].size()/2);
        if (size > left) break;
        // In the reduced trees a leaf can only be an only child.
        if (!allowLeaves && i == 0 && left > 1) continue;
        generate(limit, i, left-size, built+trees[i],allowLeaves);
    }
}

enum Mode { start, afterF, afterS, ready, packed };
struct Range { int owner = -1, lo = 0, hi = 1000000; };
vector<array<Range,5>> cache;
int serial = 0;

struct Search {
    Graph g;
    int n, full, id;
    vector<vector<int>> takes;

    explicit Search(const Graph& graph) :
        g(graph), n(int(g.size())), full(bit(n)-1), id(++serial), takes(n) {
        require(n <= 21);
        if (int(cache.size()) <= full) cache.resize(full+1);
        // takes[i] contains each pair that can jump onto i.
        for (int i = 0; i < n; ++i)
            for (int v = g[i]; v; v &= v-1) {
                int j = ix(v);
                for (int w = g[j] ^ bit(i); w; w &= w-1)
                    takes[i].push_back(bit(j) | (w & -w));
            }
    }

    // Search backwards. In modes start, afterF, afterS the word is
    // exactly empty, F, S from a one-hole start. Its cost is prepaid.
    // ready requires the two-letter prefix. packed starts full and
    // allows any word. In both cases c is the inclusive total budget.
    bool reach(int s, Mode mode, int c = 0) {
        auto& memo = cache[s][mode];
        if (memo.owner != id) memo = Range{id};
        if (c >= memo.hi) return true;
        if (c < memo.lo) return false;
        bool ok = mode == start && pc(full ^ s) == 1;
        if (mode == afterF && (s & 1)) ok = reach(s ^ 1, start);
        if (mode == afterS && !(s & 1))
            for (int i = s & g[0]; i && !ok; i &= i-1)
                ok = reach(s ^ 1 ^ (i & -i), start);

        if (mode == ready || mode == packed) {
            int base = mode == ready ? pairCost+unit : 0;
            if (c < base) return false;
            if (mode == packed) ok = s == full;
            else {
                // Undo the last letter of SF, FS, FF or FE.
                if (s & 1) ok = reach(s ^ 1, afterS);
                else for (int i = s & g[0]; i && !ok; i &= i-1)
                    ok = reach(s ^ 1 ^ (i & -i), afterF);
                if (!ok && c >= 2*pairCost) ok = reach(s ^ 1, afterF);
            }
            // With an empty root, toggle it and a child: undo S or R
            // according as that child is occupied or empty. Toggling
            // the root alone undoes F or E, according to its occupancy.
            if (!ok && c >= base+unit && !(s & 1))
                for (int i = g[0]; i && !ok; i &= i-1)
                    ok = reach(s ^ 1 ^ (i & -i), mode, c-unit);
            if (!ok && c >= base+pairCost)
                ok = reach(s ^ 1, mode, c-pairCost);
        }
        // Reverse each possible last internal jump. The peg count rises.
        for (int i = s; i && !ok; i &= i-1) {
            for (int t : takes[ix(i)]) if (!(t & s) && reach(s ^ (i & -i) ^ t, mode, c)) {
                ok = true;
                break;
            }
        }
        if (ok) memo.hi = c;
        else memo.lo = c+1;
        return ok;
    }

    bool subset(int m, Mode mode, int c) {
        for (int r = m; r; r &= r-1) if (reach(m ^ (r & -r), mode, c)) return true;
        if (reach(m, mode, c)) return true;
        for (int i = m; i; i &= i-1) for (int j = i&(i-1); j; j &= j-1)
            if (reach(m ^ (i&-i) ^ (j&-j), mode, c)) return true;
        return false;
    }

    template<class F> void independent(int avail, int chosen, F& visit) {
        if (!avail) { visit(chosen); return; }
        int i = ix(avail);
        avail ^= bit(i);
        independent(avail, chosen, visit);
        independent(avail & ~g[i], chosen | bit(i), visit);
    }
    template<class F> void targets(F visit) {
        int avail = full, chosen = 0;
        for (int i = 0; i < n; ++i) if (pc(g[i]) == (i != 0)) {
            chosen |= bit(i);
            avail &= ~(bit(i) | g[i]);
        }
        independent(avail, chosen, visit);
    }
};

// New vertices have to be deep enough to use minimality of the sum
// of depths, even if an unselected parent becomes a new leaf.
int exchange(Search& d, int m, int depthLimit, int kp) {
    const auto& g = d.g;
    const int n = d.n, c = power(n-kp) + lambda(m);
    vector<int> depth(n), candidates;
    for (int i = 1; i < n; ++i) depth[i] = depth[ix(g[i])] + 1;
    vector<int> eligible;
    for (int i = n-1; i > 0; --i) if (!(m & bit(i)) && depth[i] >= depthLimit) {
        int x = ix(g[i]);
        if (!(m & bit(x)) && pc(g[x]) == 2-(x==0)) {
            if (depth[x] < depthLimit || !(m & bit(ix(g[x])))) continue;
        }
        eligible.push_back(i);
        candidates.push_back(bit(i));
    }
    for (int i : eligible) for (int j : eligible)
        if (j < i && !(g[i] & bit(j))) candidates.push_back(bit(i) | bit(j));

    vector<int> good(n), bad(n);
    auto chord = [&](int i, int j) {
        if (good[i] & bit(j)) return true;
        if (bad[i] & bit(j)) return false;
        auto h = g;
        link(h, i, j);
        bool yes = Search(h).subset(m, ready, c);
        auto& table = yes ? good : bad;
        table[i] |= bit(j);
        table[j] |= bit(i);
        return yes;
    };

    for (int add : candidates) {
        int allowed = m;
        for (int t = add; t; t &= t-1) allowed &= ~g[ix(t)];
        if (pc(allowed)+pc(add) < pc(m)-2) continue;
        for (int old = allowed; ; old = (old-1) & allowed) {
            int j = old | add;
            if (pc(j) >= pc(m)-2 && d.reach(j, ready, c)) {
                bool ok = true;
                for (int t = add; t && ok; t &= t-1) {
                    int y = ix(t), x = ix(g[y]);
                    // Internal edges invalidating the new independent set.
                    for (int v = j ^ bit(y); v && ok; v &= v-1) ok = chord(y, ix(v));
                    if (!(m & bit(x)) && pc(g[x]) == 2-(x==0)) {
                        // Also test every possible internal obstacle to q -> x.
                        int q = ix(g[x]);
                        for (int v = m ^ bit(q); v && ok; v &= v-1) ok = chord(x, ix(v));
                    }
                }
                if (ok) return pc(add);
            }
            if (!old) break;
        }
    }
    return 0;
}

struct Example { string code; int target; };
vector<Example> missed[26];
int attempts[26][6]{}, swaps[26][6]{}, extra[26][6]{};
int attached[26]{}, smaller[26]{}, dominating[4]{}, expandedAbove[4]{};
vector<string> sideTrees;

// If i has no selected neighbour in the tree and has a branching
// parent, minimality rules out external selected neighbours at this
// depth. A maximal independent set forces at least one internal chord.
bool forced(Search& d, int m, int limit, int kp) {
    int c = power(d.n-kp)+lambda(m);
    vector<int> depth(d.n);
    for (int i = 1; i < d.n; ++i) {
        int p = ix(d.g[i]);
        depth[i] = depth[p]+1;
        if (depth[i] < limit || (m & (bit(i) | d.g[i]))) continue;
        if (pc(d.g[p]) < 2+(p != 0)) continue;
        bool ok = true;
        for (int r = m; r && ok; r &= r-1) {
            Graph g = d.g;
            link(g,i,ix(r));
            ok = Search(g).subset(m,ready,c);
        }
        if (ok) return true;
    }
    return false;
}

// Reopen the next level, trying every forest of at most 'left'
// side vertices and either target value of the new parent.
void reopen(const string& code, int m, int row, int left, int steps) {
    require(steps > 0);
    for (const string& t : sideTrees) {
        int a = int(t.size()/2)-1;
        if (a > left) break;
        Graph g = decode(t);
        for (int u = 0; u < bit(a+1); ++u) {
            if (u & m & 1) continue;
            bool ok = true;
            for (int i = 0; i <= a; ++i) {
                if ((u & bit(i)) && (u & g[i])) ok = false;
                if (i && pc(g[i]) == 1 && !(u & bit(i))) ok = false;
            }
            if (!ok) continue;
            ++expandedAbove[row];
            string tree = t.substr(0,t.size()-1)+code+")";
            int goal = (m << (a+1)) | u;
            Search d(decode(tree));
            if (d.subset(goal,ready,power(d.n-15)+lambda(goal))) continue;
            if (exchange(d,goal,left-a+1,15)) continue;
            if (forced(d,goal,left-a+1,15)) continue;
            reopen(tree,goal,row,left-a,steps-1);
        }
    }
}

// Row 2 handles both one and two side vertices. A successful subset
// in that row suffices for adding a leaf at the next size. Neither an
// exchange nor a maximality argument is inherited by a larger tree.
void direct(Search& d, const string& code, int m) {
    if (d.n <= 15) {
        ++smaller[d.n];
        if (!d.subset(m,ready,pairCost+lambda(m)))
            missed[d.n].push_back({code,m});
        return;
    }
    for (int row : {0,2,3,4,5}) {
        int kp = row == 0 ? 15 : 16-row;
        ++attempts[d.n][row];
        if (d.subset(m,ready,power(d.n-kp)+lambda(m))) break;
        if (row == 2) missed[d.n].push_back({code,m});
        if (row < 5 && exchange(d,m,row+1,kp)) {
            ++swaps[d.n][row];
            continue;
        }
        ++extra[d.n][row];
        require(row <= 3);
        if (forced(d,m,row+1,kp)) ++dominating[row];
        else reopen(code,m,row,row,3);
    }
}

// A removed leaf had an unselected non-leaf as parent. Reinsert it
// as the first child. Orders and repeated presentations are harmless.
void reattach(int n) {
    for (const auto& [code,m] : missed[n-1]) {
        int i = 0;
        for (int p = 0; p+1 < int(code.size()); ++p) if (code[p] == '(') {
            ++i;
            if (code[p+1] == ')' || (m & bit(i-1))) continue;
            string tree = code.substr(0,p+1)+"()"+code.substr(p+1);
            int goal = (m & (bit(i)-1)) | bit(i) | ((m & -bit(i)) << 1);
            auto g = decode(tree);
            if (n >= 17 && pc(g[0]) == 1) continue;
            Search d(g);
            direct(d,tree,goal);
            ++attached[n];
        }
    }
}

using Costs = array<int,6>;
using Group = map<Costs,vector<Example>>;
Group groups[16];
Costs worst[16];
int smallCount = 0;

void small(Search& d, const string& code, int m) {
    ++smallCount;
    Costs price{};
    for (int row = 0; row < 6; ++row) {
        auto test = [&](int c) {
            auto run = [&](Mode mode) {
                if (row >= 4) return d.subset(m, mode, c);
                if (row >= 2) for (int r = m; r; r &= r-1)
                    if (d.reach(m ^ (r&-r), mode, c)) return true;
                return d.reach(m,mode,c);
            };
            return ((row & 1) && run(ready)) || run(packed);
        };
        int lo = -1, hi = 51*unit;
        if (d.n >= 12) {
            // Use only selected rows, with a cap on the search.
            hi = (d.n == 12 ? 50 : 25)*unit;
            if (row < (d.n == 12 ? 2 : 3) || !test(hi)) {
                worst[d.n][row] = price[row] = 100000;
                continue;
            }
        } else require(test(hi));
        while (hi-lo > 1) {
            int mid = (hi+lo)/2;
            if (test(mid)) hi = mid;
            else lo = mid;
        }
        price[row] = hi;
        worst[d.n][row] = max(worst[d.n][row], hi);
    }
    groups[d.n][price].push_back({code,m});
}

// Allocate at most one hole and at most two omissions in total.
// Adding a child uses a six-entry minimum-cost table.
constexpr int inf = 10000000;
Costs combine(Costs a, Costs b) {
    Costs result;
    result.fill(inf);
    for (int i = 0; i < 6; ++i) for (int j = 0; j+i < 6; ++j) if (!(i & j & 1))
        result[i+j] = min(result[i+j], a[i]+b[j]);
    return result;
}

int partitions = 0;
long long expanded[26]{};
using Lists = vector<const vector<Example>*>;

map<string,vector<int>> todo;
void cases(const Lists& lists, int i, const string& code, int m, bool rootAllowed) {
    if (i < int(lists.size())) {
        for (const auto& e : *lists[i]) {
            int offset = 1 + int(code.size()/2);
            cases(lists, i+1, code+e.code, m | (e.target << offset),
                  rootAllowed && !(e.target & 1));
        }
        return;
    }
    string full = "(" + code + ")";
    ++expanded[full.size()/2];
    todo[full].push_back(m);
    if (rootAllowed) todo[full].push_back(m+1);
}

// If only an upper bound is known, allow for the possibility that
// the optimum is an integral number of single requests, all R.
bool trouble(int n, int value, bool upper) {
    if (value > power(n-16)+unit) return true;
    if (!upper && value % unit != 0) return false;
    return (n == 19 && value >= 4*unit) || (n == 20 && value >= 7*unit);
}
void profile(int n, const vector<int>& parts, Lists& lists, Costs sum) {
    int i = int(lists.size());
    if (i == int(parts.size())) {
        if (trouble(n,sum[5],false)) cases(lists,0,"",0,true);
        return;
    }
    for (const auto& [price,list] : groups[parts[i]]) {
        auto s = combine(sum,price), upper = s;
        for (int k = i+1; k < int(parts.size()); ++k) upper = combine(upper,worst[parts[k]]);
        if (trouble(n,upper[5],true)) {
            lists.push_back(&list);
            profile(n,parts,lists,s);
            lists.pop_back();
        }
    }
}
void partition(int n, int left, int high, vector<int>& parts, Costs sum) {
    if (left) {
        for (int k = min(left,high); k >= 2; --k) {
            parts.push_back(k);
            partition(n,left-k,k,parts,combine(sum,worst[k]));
            parts.pop_back();
        }
        return;
    }
    ++partitions;
    if (!trouble(n,sum[5],true)) return;
    Lists lists;
    profile(n,parts,lists,Costs{});
}
void report(int n) {
    cout << n << " " << attached[n] << " " << expanded[n] << " " << missed[n].size();
    for (int row : {0,2,3,4,5})
        cout << " " << attempts[n][row] << "/" << swaps[n][row] << "/" << extra[n][row];
    cout << endl;
}
} // namespace

int main() {
    verify_order();
    for (int n = 1; n <= 4; ++n) generate(int(trees.size()),0,n-1,"",true);
    sideTrees.swap(trees);
    require(sideTrees.size() == 8);
    for (int n = 1; n <= 18; ++n) {
        int first = int(trees.size());
        generate(first,0,n-1,"");
        for (int j = first; j < int(trees.size()); ++j) {
            Graph g = decode(trees[j]);
            if (n >= 17 && pc(g[0]) == 1) continue;
            Search d(g);
            d.targets([&](int m) {
                if (n <= 15) small(d,trees[j],m);
                direct(d,trees[j],m);
            });
        }
        reattach(n);
        if (n <= 15) cout << n << " " << smaller[n] << " " << missed[n].size() << endl;
        else report(n);
        if (n == 15) cout << "profiles " << smallCount << endl;
    }
    for (int n = 19; n <= 25; ++n) {
        vector<int> parts;
        partition(n,n-1,15,parts,Costs{});
        if (n > 21) require(todo.empty());
        for (const auto& [code,goals] : todo) {
            Search d(decode(code));
            for (int m : goals) direct(d,code,m);
        }
        todo.clear();
        reattach(n);
        report(n);
    }
    require(smallCount == 82344 && partitions == 1213);
    require(expanded[19] == 61575 && expanded[20] == 12865 && expanded[21] == 247);
    require(dominating[0] == 4 && expandedAbove[0] == 7 &&
            expandedAbove[2] == 62 && expandedAbove[3] == 13);
    cout << "partitions " << partitions << endl;
    for (int row : {0,2,3})
        cout << "extra " << row << " " << dominating[row] << " " << expandedAbove[row] << endl;
}
