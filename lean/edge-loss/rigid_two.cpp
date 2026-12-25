// Problem 13. Strict prices and the shape theorem for a loss of two pegs.
// Based on save_six.cpp. See Rigidity2.md for the reductions used here.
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
        require(n <= 19);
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

// The rationally scaled bound implies the real bound with factor 37/40.
int strict(int k) { return (23*power(k))/25; }
struct Stats {
    int trees = 0, targets = 0, single = 0, twice = 0, residual = 0, chords = 0;
} stats[20];

// New vertices have to be deep enough to use minimality of the sum
// of depths, even if an unselected parent becomes a new leaf.
int exchange(Search& d, int m, int depthLimit) {
    const auto& g = d.g;
    const int n = d.n, c = strict(n-12) + lambda(m);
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


// The only failures after the controlled exchanges of Save6.
// The order is fixed by the rooted-tree labels in the table.
struct Tail { string tree, selection; };
const Tail tails[] = {
    {"(((()(((((((()))((()))))))))))", "010110010101101"},
    {"((((()(((((((())(())))))))))))", "101011001010101"},
    {"((((((()))((((()))((()))))))))", "101010110101101"},
    {"(((((((((()))))((((())))))))))", "010101010110101"},
    {"((((((((((((())(()))))))))))))", "010100101010101"},
    {"((((((((((((((()))))))))))))))", "101010010100101"},
};
int number(const string& s) {
    int v = 0;
    for (int i = 0; i < int(s.size()); ++i) if (s[i] == '1') v |= bit(i);
    return v;
}

int seen[6]{};
void endCase(Search& d, int m) {
    const int n = d.n;
    auto& r = stats[n];
    ++r.targets;
    if (d.subset(m, ready, strict(n-12)+lambda(m))) return;
    const int count = exchange(d,m,1);
    if (count == 1) ++r.single;
    else if (count == 2) ++r.twice;
    else {
        ++r.residual;
        for (int i = 0; i < 6; ++i)
            if (m == number(tails[i].selection) && d.g == decode(tails[i].tree)) {
                ++seen[i];
                return;
            }
        require(false);
    }
}

int internalCases = 0, survivors = 0;
void internal(const Graph& g, int m, int index, int after = -1) {
    ++internalCases;
    Search d(g);
    int c = strict(3)+lambda(m);
    // A subset of M works on every supergraph preserving M.
    if (d.subset(m,ready,c)) return;

    // Other independent terminals need only work on this one graph.
    bool done = false;
    auto test = [&](int j) {
        if (!done && (j & 1) <= (m & 1) && pc(j) >= pc(m)-1)
            done = d.reach(j,ready,c);
    };
    d.independent(d.full,0,test);
    if (!done) {
        // Verify both the induced graph and the non-strict price,
        // the latter used to dispose of chords higher up the path.
        ++survivors;
        require(index == 2 || index == 3);
        auto h = decode(tails[index].tree);
        if (index == 3) { link(h,6,9); link(h,11,14); }
        require(g == h && d.subset(m,ready,power(3)+lambda(m)));
        cout << "survivor " << index+1 << (index == 2 ? " Six" : " TwoSquares") << "\n";
    }
    // Increasing edge labels represent each set of additions once.
    for (int i = 0; i < d.n; ++i) for (int j = 0; j < i; ++j)
        if (i*d.n+j > after && !(g[i] & bit(j)) &&
            (!(m & bit(i)) || !(m & bit(j)))) {
            auto h = g;
            link(h,i,j);
            internal(h,m,index,i*d.n+j);
        }
}

int swapRoot(int s, int y) {
    return ((s ^ (s >> y)) & 1) ? s ^ 1 ^ bit(y) : s;
}
int rotations = 0, nearCases[5]{}, nearMiss[5]{};
void crossing(int index, int m) {
    // A chord from the h-th ancestor to y inside the tail.
    const auto& code = tails[index].tree;
    const Graph g = decode(code);
    require(g.size() == 15);
    for (int y = 1; y < 15; ++y) {
        // A remote ancestor: detach the entire tail, reroot at y.
        auto f = g;
        for (int& row : f) row = swapRoot(row,y);
        swap(f[0],f[y]);
        require(Search(f).subset(swapRoot(m,y),ready,17*unit));
        ++rotations;
        for (int h = 1; h <= 4; ++h) {
            auto r = decode(string(h,'(') + code + string(h,')'));
            link(r,0,y+h);
            Search d(r);
            for (int v = 0; v < bit(h); ++v) {
                int w = v | (m << h);
                if ((w & (w >> 1)) & (bit(h)-1)) continue;
                if ((v & 1) && (m & bit(y))) continue;
                ++nearCases[h];
                if (!d.subset(w,ready,strict(3+h)+lambda(w))) {
                    // A selected ancestor would contradict minimum depth:
                    // the parent of y is selected and can lose its child.
                    ++nearMiss[h];
                    require(index == 5 && (!(v & 1) || (m & bit(ix(g[y])))));
                }
            }
        }
    }
}
void verifyTails() {
    for (int i = 0; i < 6; ++i) {
        int m = number(tails[i].selection);
        crossing(i,m);
        internal(decode(tails[i].tree),m,i);
    }
    cout << "rotations " << rotations << ", near misses";
    for (int i = 1; i <= 4; ++i) cout << " " << nearMiss[i] << "/" << nearCases[i];
    cout << "\ninternal " << internalCases << ", survivors " << survivors << endl;
    require(survivors == 2);
}

// The four costs allow, respectively, neither option, a hole, an
// omission, or both. Keep the joint vector, as its worst entries
// need not occur on the same tree or the same target.
using Costs = array<int,4>;
struct Example { string code; int target; };
using Group = map<Costs,vector<Example>>;
Group groups[12];
Costs worst[12];
int smallCount = 0;

void small(Search& d, const string& code, int m) {
    ++smallCount;
    Costs price{};
    for (int row = 0; row < 4; ++row) {
        auto test = [&](int c) {
            auto run = [&](Mode mode) {
                return row & 2 ? d.subset(m, mode, c) : d.reach(m, mode, c);
            };
            return ((row & 1) && run(ready)) || run(packed);
        };
        int lo = -1, hi = 51*unit;
        require(test(hi));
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
    Costs result{inf,inf,inf,inf};
    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) if (!(i & j))
        result[i|j] = min(result[i|j], a[i]+b[j]);
    return result;
}

int partitions = 0, refined = 0, concrete = 0;
using Lists = vector<const vector<Example>*>;

void examples(const Lists& lists, int pos, const string& code, int m, bool rootAllowed) {
    if (pos < int(lists.size())) {
        for (const auto& e : *lists[pos]) {
            int offset = 1 + int(code.size()/2);
            examples(lists, pos+1, code+e.code, m | (e.target << offset),
                     rootAllowed && !(e.target & 1));
        }
        return;
    }
    ++concrete;
    Search d(decode("(" + code + ")"));
    require(d.n == 18);
    endCase(d, m);
    if (rootAllowed) endCase(d, m+1);
}

void refine(const vector<int>& parts, Costs sum, Lists& lists) {
    int pos = int(lists.size());
    if (pos == int(parts.size())) {
        if (sum[3] > strict(5)+unit) examples(lists, 0, "", 0, true);
        return;
    }
    for (const auto& [price, list] : groups[parts[pos]]) {
        lists.push_back(&list);
        refine(parts, combine(sum, price), lists);
        lists.pop_back();
    }
}

void partition(int n, int left, int high, vector<int>& parts, Costs sum) {
    if (left) {
        for (int i = 1; i <= min(left, high); ++i) {
            parts.push_back(i);
            partition(n, left-i, i, parts, combine(sum, worst[i]));
            parts.pop_back();
        }
        return;
    }
    ++partitions;
    if (sum[3] <= strict(n-13)+unit) return;
    require(n == 18);
    ++refined;
    Lists lists;
    refine(parts, Costs{}, lists);
}

// For n = 18,19 and one large child, first use the worst price
// of a full forest of size a. Expand only unresolved pairs.
int tried = 0, expanded = 0;
void large(Search& d, const string& code, int m, int n) {
    int a = n-1-d.n;
    require(3 <= a && a <= 5);
    int budget = strict(n-13)+unit-worst[a][0];
    ++tried;
    if (d.subset(m, ready, budget) || d.subset(m, packed, budget)) return;
    ++expanded;
    for (const auto& f : trees) {
        if (int(f.size()) > 2*(a+1)) break;
        if (int(f.size()) != 2*(a+1)) continue;
        Search rest(decode(f));
        Search whole(decode(f.substr(0,f.size()-1)+code+")"));
        require(whole.n == n);
        rest.targets([&](int t) {
            if (!(t & m & 1)) endCase(whole, t | (m << (a+1)));
        });
    }
}

void smallForests() {
    require(worst[1][0] == 0);
    for (int i = 2; i <= 11; ++i)
        require(1000*worst[i][0] <= 4737*i*unit);
    int sum[10]{};
    for (int i = 1; i <= 9; ++i) {
        for (int j = 1; j <= i; ++j) sum[i] = max(sum[i], sum[i-j]+worst[j][0]);
        if (3 <= i && i <= 5) require(sum[i] == worst[i][0]);
        if (6 <= i) require(sum[i]+power(4) <= strict(i));
    }
    require(sum[5]+power(5) <= strict(6));
    require(sum[5]+power(6) <= strict(7));
    require(sum[6]+power(5) <= strict(7));
    vector<int> parts;
    for (int n = 18; n <= 22; ++n) partition(n, n-1, 11, parts, Costs{});
}
} // namespace

int main(int argc, char** argv) {
    verify_order();
    verifyTails();
    if (argc == 2 && string(argv[1]) == "--tails-only") return 0;
    require(argc == 1);
    for (int n = 1; n <= 17; ++n) {
        int first = int(trees.size());
        generate(first, 0, n-1, "");
        for (int k = first; k < int(trees.size()); ++k) {
            const auto& code = trees[k];
            auto g = decode(code);
            if (n >= 16 && pc(g[0]) == 1) continue;
            Search d(g);
            if (n >= 15) ++stats[n].trees;
            d.targets([&](int m) {
                if (n <= 11) small(d, code, m);
                else if (n <= 14) {
                    large(d, code, m, 18);
                    if (n == 14) large(d, code, m, 19);
                } else endCase(d, m);
            });
        }
        if (n == 11) {
            smallForests();
            cout << "small " << smallCount << ", partitions " << partitions
                 << ", refined " << refined << ", concrete " << concrete << endl;
        }
        if (n == 14)
            cout << "large " << tried << ", expanded " << expanded << endl;
        if (n >= 15) cout << "checked order " << n << endl;
    }
    cout << "order trees targets one two residual chords\n";
    for (int n = 15; n <= 19; ++n) {
        const auto& r = stats[n];
        cout << n << " " << r.trees << " " << r.targets << " " << r.single << " "
             << r.twice << " " << r.residual << " " << r.chords << "\n";
    }
    for (int value : seen) require(value == 1);
    require(stats[15].trees == 87811 && stats[15].targets == 1091986);
    require(stats[16].trees == 147570 && stats[16].targets == 1640762);
    require(stats[17].trees == 399466 && stats[17].targets == 5318144);
}
