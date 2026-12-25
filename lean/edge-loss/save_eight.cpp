// Problem 13. Two omissions and a saving of eight for a three-peg loss.
// Based on rigid_two.cpp. See Save8.md for the reductions used here.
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
    for (int x = -120; x <= 120; ++x) for (int y = -120; y <= 120; ++y) {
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
void generate(int limit, int first, int left, const string& built) {
    if (!left) {
        trees.push_back("(" + built + ")");
        return;
    }
    for (int i = first; i < limit; ++i) {
        int size = int(trees[i].size()/2);
        if (size > left) break;
        generate(limit, i, left-size, built+trees[i]);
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

// s = 1,2,3 side vertices in total above a terminal tree. In exceptional
// cases reopen its first s ancestors, including all their side forests.
int casesAbove[4]{};
void extend(int s, int steps, int remaining, const string& code, int target) {
    if (steps == s) {
        if (remaining == s) return;  // no nearby branching
        Search d(decode(code));
        ++casesAbove[s];
        require(d.subset(target, ready, power(d.n-14)+lambda(target)));
        return;
    }
    for (const string& forest : trees) {
        int a = int(forest.size()/2)-1;
        if (a > remaining) break;
        auto t = decode(forest);
        for (int m = 0; m < bit(a+1); ++m) {
            if (m & target & 1) continue;
            bool ok = true;
            for (int i = 0; i <= a; ++i) {
                if ((bit(i)&m) && (t[i]&m)) ok = false;
                if (i && pc(t[i]) == 1 && !(bit(i)&m)) ok = false;
            }
            if (ok) extend(s, steps+1, remaining-a, forest.substr(0,forest.size()-1)+code+")",
                           m | (target << (a+1)));
        }
    }
}

int checked[4][22]{}, swapped[4][22]{}, deferred[4][22]{};
void direct(Search& d, int m, const string& code) {
    for (int k = 0; k < 4; ++k) {
        int kp = 14-k;
        ++checked[k][d.n];
        int budget = power(d.n-kp)+lambda(m);
        // A subset wins for all remaining rows.
        if (d.subset(m, ready, budget)) break;
        if (k != 3 && exchange(d, m, 2*k+1, kp)) {
            ++swapped[k][d.n];
            continue;
        }
        ++deferred[k][d.n];
        require(d.n == 15 && k < 3);
        if (k == 0) {
            // With no side branches, vertex 1 has no external neighbour
            // by minimality. Some internal edge to m must dominate it.
            int i = 1;
            require(pc(d.g[0]) >= 2 && (d.g[0] & bit(i)) && !(m & bit(i)) && !(d.g[i]&m));
            for (int r = m; r; r &= r-1) {
                auto h = d.g;
                link(h, i, ix(r));
                require(Search(h).subset(m, ready, budget));
            }
        } else if (k == 1) {
            extend(1,0,1,code,m);
            extend(2,0,2,code,m);
        } else {
            extend(3,0,3,code,m);
        }
    }
}

using Costs = array<int,6>;
struct Example { string code; int target; };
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
            // Large children only use a capped two-omission search.
            hi = 13*unit;
            if (row < 4 || !test(hi)) {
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
long long expanded[25]{};
using Lists = vector<const vector<Example>*>;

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
    Search d(decode(full));
    ++expanded[d.n];
    direct(d,m,full);
    if (rootAllowed) direct(d,m+1,full);
}

// If only an upper bound is known, allow for the possibility that
// the optimum is an integral number of single requests, all R.
bool trouble(int n, int value, bool upper) {
    if (value > power(n-15)+unit) return true;
    if (!upper && value % unit != 0) return false;
    return (n == 18 && value >= 4*unit) || (n == 19 && value >= 7*unit);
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
        for (int k = min(left,high); k >= 1; --k) {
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
    cout << n;
    for (int k = 0; k < 4; ++k)
        cout << " " << checked[k][n] << "/" << swapped[k][n] << "/" << deferred[k][n];
    cout << endl;
}
} // namespace

int main() {
    verify_order();
    for (int i = 1; i <= 17; ++i) {
        int first = int(trees.size());
        generate(first,0,i-1,"");
        for (int j = first; j < int(trees.size()); ++j) {
            const auto& code = trees[j];
            auto g = decode(code);
            if (i >= 16 && pc(g[0]) == 1) continue;
            Search d(g);
            d.targets([&](int m) {
                if (i <= 14) small(d,code,m);
                else direct(d,m,code);
            });
        }
        if (i == 14) {
            require(worst[1][0] == 0 && worst[2][0] == pairCost &&
                    worst[3][0] == pairCost+unit && worst[4][0] == 2*pairCost);
            cout << "profiles " << smallCount << endl;
            vector<int> parts;
            for (int n = 18; n <= 24; ++n) {
                partition(n,n-1,14,parts,Costs{});
                cout << "expanded " << expanded[n] << " ";
                if (n <= 20) report(n);
                else {
                    cout << n << endl;
                    require(!expanded[n]);
                }
            }
            cout << "partitions " << partitions << endl;
            require(partitions == 4664 && smallCount == 504060);
        }
        if (i >= 15) report(i);
    }
    cout << "reopened";
    for (int s = 1; s <= 3; ++s) cout << " " << casesAbove[s];
    cout << "\n";
    require(checked[0][15] == 1091986 && checked[0][16] == 1640762 && checked[0][17] == 5318144);
    require(casesAbove[1] == 3 && casesAbove[2] == 45 && casesAbove[3] == 134);
}
