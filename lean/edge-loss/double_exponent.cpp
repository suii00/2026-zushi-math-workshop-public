// Problem 13. A full step saved off the two canonical shapes.
// Based on rigid_two.cpp and save_eight.cpp. See DoubleExponent.md for the reductions used here.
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
    for (int x = -140; x <= 140; ++x) for (int y = -140; y <= 140; ++y) {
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
    bool forwardOnly;
    vector<vector<int>> takes;

    explicit Search(const Graph& graph, bool forward = false) :
        g(graph), n(int(g.size())), full(bit(n)-1), id(++serial), forwardOnly(forward), takes(n) {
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
                if (!ok && c >= 2*pairCost && (!forwardOnly || (s & 1)))
                    ok = reach(s ^ 1, afterF);
            }
            // With an empty root, toggle it and a child: undo S or R
            // according as that child is occupied or empty. Toggling
            // the root alone undoes F or E, according to its occupancy.
            if (!ok && c >= base+unit && !(s & 1))
                for (int i = g[0]; i && !ok; i &= i-1)
                    if (!forwardOnly || (s & (i & -i)))
                        ok = reach(s ^ 1 ^ (i & -i), mode, c-unit);
            if (!ok && c >= base+pairCost && (!forwardOnly || (s & 1)))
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
        return reach(m, mode, c);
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

struct Stats {
    int targets = 0, exchanged = 0, residual = 0, chords = 0;
} stats[22];

// New vertices have to be deep enough to use minimality of the sum
// of depths, even if an unselected parent becomes a new leaf.
int exchange(Search& d, int m, int depthLimit) {
    const auto& g = d.g;
    const int n = d.n, c = power(n-13) + lambda(m);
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
        ++stats[n].chords;
        bool yes = Search(h).subset(m, ready, c);
        auto& table = yes ? good : bad;
        table[i] |= bit(j);
        table[j] |= bit(i);
        return yes;
    };

    for (int add : candidates) {
        int allowed = m;
        for (int t = add; t; t &= t-1) allowed &= ~g[ix(t)];
        if (pc(allowed)+pc(add) < pc(m)-1) continue;
        for (int old = allowed; ; old = (old-1) & allowed) {
            int j = old | add;
            if (pc(j) >= pc(m)-1 && d.reach(j, ready, c)) {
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


struct Tail { string code; int goal; };
const Tail tails[] = {
    {"(((()(((((())))))(((((()))))))))", 42650},
    {"((((()(((((((()))((())))))))))))", 46388},
    {"((((()(((((((()))((())))))))))))", 46389},
    {"(((((()(((((((())(()))))))))))))", 43625},
    {"(((((()(((((((())(()))))))))))))", 43626},
    {"(((((((()))((((()))((())))))))))", 46506},
    {"((((((((((()))))((((()))))))))))", 44372},
    {"((((((((((()))))((((()))))))))))", 44373},
    {"(((((((((((((())(())))))))))))))", 43668},
    {"(((((((((((((())(())))))))))))))", 43669},
    {"((((((((((((((()()))))))))))))))", 54442},
    {"(((((((((((((((())))))))))))))))", 42281},
    {"(((((((((((((((())))))))))))))))", 42282},
};
int seen[13]{}, lifted[18][3]{};

// Only the first ancestor has to be put back. It has no other children.
void direct(Search& d, int m, const string& code) {
    const int n = d.n;
    ++stats[n].targets;
    if (d.subset(m,ready,power(n-13)+lambda(m))) return;
    if (exchange(d,m,1)) {
        ++stats[n].exchanged;
        return;
    }
    ++stats[n].residual;
    require(n == 15 || n == 16);
    string longer = "(" + code + ")";
    Search parent(decode(longer));
    for (int z = 0; z <= 1-(m&1); ++z) {
        int w = 2*m+z;
        ++lifted[n][0];
        if (parent.subset(w,ready,power(n+1-13)+lambda(w))) continue;
        if (exchange(parent,w,1)) {
            ++lifted[n][1];
            continue;
        }
        ++lifted[n][2];
        int i = 0;
        while (i < 13 && !(tails[i].code == longer && tails[i].goal == w)) ++i;
        require(i < 13);
        ++seen[i];
    }
}

// A long main path with five other vertices at the first branching.
void pathCase() {
    Search path(decode(string(15,'(')+string(15,')')));
    int tried = 0, changed = 0;
    path.targets([&](int m) {
        ++tried;
        if (path.subset(m,ready,power(6)+lambda(m))) return;
        ++changed;
        require(exchange(path,m,6));
    });
    cout << "path " << tried << " changed " << changed << endl;
}

int swapRoot(int s, int y) {
    return ((s ^ (s >> y)) & 1) ? s ^ 1 ^ bit(y) : s;
}
int rotations = 0, nearCases[6]{}, nearMiss[6]{};
int crossing(const string& code, int m) {
    const Graph g = decode(code);
    int banned = 0;
    require(g.size() == 16);
    for (int y = 1; y < 16; ++y) {
        // Detach the whole tail and root it at y. The intervening
        // path may have unselected leaves, so use its full price.
        auto f = g;
        for (int& row : f) row = swapRoot(row,y);
        swap(f[0],f[y]);
        Search reroot(f);
        int target = swapRoot(m,y);
        int limit = 4;
        if (!reroot.subset(target,ready,23*unit)) {
            require(reroot.subset(target,ready,36*unit));
            limit = 5;
        }
        ++rotations;
        for (int h = 1; h <= limit; ++h) {
            auto r = decode(string(h,'(') + code + string(h,')'));
            link(r,0,y+h);
            Search d(r);
            for (int v = 0; v < bit(h); ++v) {
                int w = v | (m << h);
                if ((w & (w >> 1)) & (bit(h)-1)) continue;
                if ((v & 1) && (m & bit(y))) continue;
                ++nearCases[h];
                if (!d.subset(w,ready,power(3+h)+lambda(w))) {
                    ++nearMiss[h];
                    if (v & 1) banned |= bit(y);
                }
            }
        }
    }
    return banned;
}

int internalCases = 0, survivors = 0;
void internal(const Graph& g, int m, int index, int banned, int after = -1) {
    ++internalCases;
    Search d(g);
    int c = power(3)+lambda(m);
    if (d.subset(m,ready,c)) return;
    bool done = false;
    auto test = [&](int j) {
        if (!done && !(j & banned) && (j & 1) <= (m & 1) && pc(j) >= pc(m)-1)
            done = d.reach(j,ready,c);
    };
    d.independent(d.full,0,test);
    if (!done) {
        ++survivors;
        require((index == 5 || index == 7) && banned == 0);
        auto h = decode(tails[index].code);
        if (index == 7) { link(h,7,10); link(h,12,15); }
        require(g == h);
        // An F,S-only word with at least three letters, used for triangles.
        Search positive(g,true);
        require(positive.subset(m,ready,power(4)+lambda(m)));
        require(!positive.subset(m,ready,4*unit));
        cout << "survivor " << index+1 << (index == 5 ? " Six" : " TwoSquares") << "\n";
    }
    // Examine every compatible supergraph until a subset of m works.
    for (int i = 0; i < d.n; ++i) for (int j = 0; j < i; ++j)
        if (i*d.n+j > after && !(g[i] & bit(j)) &&
            (!(m & bit(i)) || !(m & bit(j)))) {
            auto h = g;
            link(h,i,j);
            internal(h,m,index,banned,i*d.n+j);
        }
}
void verifyTails() {
    for (int i = 0; i < 13; ++i) {
        int before[6]{};
        for (int h = 1; h <= 5; ++h) before[h] = nearMiss[h];
        int m = tails[i].goal, banned = crossing(tails[i].code,m);
        if (i == 5 || i == 7) {
            for (int h = 1; h <= 5; ++h) require(before[h] == nearMiss[h]);
        }
        if (banned) cout << "avoid " << i+1 << " mask " << banned << "\n";
        internal(decode(tails[i].code),m,i,banned);
    }
    cout << "rotations " << rotations << ", near misses";
    for (int h = 1; h <= 5; ++h) cout << " " << nearMiss[h] << "/" << nearCases[h];
    cout << "\ninternal " << internalCases << ", survivors " << survivors << endl;
    require(survivors == 2);
}

using Costs = array<int,4>;
struct Example { string code; int target; };
using Group = map<Costs,vector<Example>>;
Group groups[16];
Costs worst[16];
int smallCount = 0;

void small(Search& d, const string& code, int m) {
    ++smallCount;
    Costs price{};
    for (int row = 0; row < 4; ++row) {
        auto test = [&](int c) {
            auto run = [&](Mode mode) {
                if (row >= 2) return d.subset(m, mode, c);
                return d.reach(m,mode,c);
            };
            return ((row & 1) && run(ready)) || run(packed);
        };
        int lo = -1, hi = 51*unit;
        if (d.n >= 12) {
            // Large children only use a capped one-omission search.
            hi = 20*unit;
            if (row < 3 || !test(hi)) {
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

// Allocate at most one hole and at most one omission in total.
// Adding a child uses a four-entry minimum-cost table.
constexpr int inf = 10000000;
Costs combine(Costs a, Costs b) {
    Costs result;
    result.fill(inf);
    for (int i = 0; i < 4; ++i) for (int j = 0; j+i < 4; ++j) if (!(i & j & 1))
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
    if (value > power(n-14)+unit) return true;
    if (!upper && value % unit != 0) return false;
    return n == 18 && value >= 7*unit;
}
void profile(int n, const vector<int>& parts, Lists& lists, Costs sum) {
    int i = int(lists.size());
    if (i == int(parts.size())) {
        if (trouble(n,sum[3],false)) cases(lists,0,"",0,true);
        return;
    }
    for (const auto& [price,list] : groups[parts[i]]) {
        auto s = combine(sum,price), upper = s;
        for (int k = i+1; k < int(parts.size()); ++k) upper = combine(upper,worst[parts[k]]);
        if (trouble(n,upper[3],true)) {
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
    if (!trouble(n,sum[3],true)) return;
    Lists lists;
    profile(n,parts,lists,Costs{});
}
}

int main(int argc, char** argv) {
    verify_order();
    pathCase();
    verifyTails();
    if (argc == 2 && string(argv[1]) == "--tails-only") return 0;
    require(argc == 1);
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
            cout << "profiles " << smallCount << endl;
            vector<int> parts;
            for (int n = 18; n <= 24; ++n) {
                partition(n,n-1,14,parts,Costs{});
                cout << "expanded " << n << " " << expanded[n] << endl;
                if (n > 20) require(!expanded[n]);
            }
            cout << "partitions " << partitions << endl;
            require(partitions == 4664 && smallCount == 504060);
        }
        if (i >= 15) cout << "checked order " << i << endl;
    }
    for (int n = 15; n <= 20; ++n) {
        auto r = stats[n];
        cout << n << " " << r.targets << " " << r.exchanged << " " << r.residual;
        if (n <= 16) for (int k = 0; k < 3; ++k) cout << " " << lifted[n][k];
        cout << endl;
    }
    for (int s : seen) require(s == 1);
    require(stats[15].targets == 1091986 && stats[16].targets == 1640762
            && stats[17].targets == 5318144);
}
