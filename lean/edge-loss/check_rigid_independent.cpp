// C++17. A second finite proof of the reduction in Rigidity.md, section 4.
// Generate rooted trees by multisets, search by a scalar cost, and replay
// every successful witness with both external sites explicitly present.
#include <algorithm>
#include <array>
#include <functional>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace std;

namespace {
constexpr int n = 12;
constexpr int bit(int v) { return 1 << v; }
constexpr int full = bit(n) - 1;
constexpr int parent = n, grand = n + 1;
using Tree = vector<int>;  // Parent indices in preorder. The root has parent -1.
using Graph = array<int, n>;

void check(bool ok, const char* message) {
    if (!ok) throw runtime_error(message);
}

// Canonical order on child subtrees is their order in the pool. Allow repeats.
vector<Tree> grow(int size, const vector<Tree>& pool) {
    vector<Tree> out;
    function<void(Tree, size_t)> add = [&](Tree t, size_t first) {
        if (int(t.size()) == size) {
            out.push_back(t);
            return;
        }
        for (size_t i = first; i < pool.size(); ++i) {
            if (int(t.size()+pool[i].size()) > size) break;
            Tree next = t;
            for (int p : pool[i]) next.push_back(p < 0 ? 0 : p + int(t.size()));
            add(next, i);
        }
    };
    add({-1}, 0);
    return out;
}

void edge(Graph& g, int a, int b) {
    g[a] |= bit(b);
    g[b] |= bit(a);
}

bool independent(const Graph& g, int s) {
    for (int v = 0; v < n; ++v)
        if ((s & bit(v)) && (g[v] & s)) return false;
    return true;
}

// 144/89 < phi < 89/55. Charge 89 per pair, 55 per single.
// phi^6 = 8 phi + 5. Use the lower bound on the right side.
constexpr int cap(bool root) {
    return 55 * (25*(root ? 144 : 89) + 23*(8*144 + 5*89)) / (25*89);
}
enum Stage { ready, waiting, afterS, afterF };
constexpr int key(int mask, Stage stage) { return 4*mask + stage; }
struct Move { int from, over, to; };
struct Label {
    int price = cap(true)+1, outgoing = 0, previous = -1;
    Move move{};
};
array<Label, 4*bit(n)> labels;
array<int, bit(n)> firstBit;

// One lexicographically least (price, outgoing) label per state. The existence
// proof only uses witnesses whose outgoing count is at most n. A missing
// witness does not assert that no other method could meet the bound.
void solve(const Graph& g) {
    array<vector<int>, cap(true)+1> buckets;
    labels.fill(Label{});
    auto relax = [&](int mask, Stage stage, int price, int outgoing, int prev, Move jump) {
        if (price > cap(true)) return;
        int i = key(mask, stage);
        auto& old = labels[i];
        if (old.price < price || (old.price == price && old.outgoing <= outgoing)) return;
        old = {price, outgoing, prev, jump};
        buckets[price].push_back(i);
    };
    relax(full, ready, 0, 0, -1, {});
    for (int i = 0; i < n; ++i) relax(full-bit(i), waiting, 0, 0, -1, {});

    for (int cost = 0; cost <= cap(true); ++cost) {
        auto& queue = buckets[cost];
        for (size_t j = 0; j < queue.size(); ++j) {
            int k = queue[j];
            if (labels[k].price != cost) continue;
            int s = k/4, r = labels[k].outgoing;
            Stage m = Stage(k%4);
            if (!(s & 1)) {
                relax(s+1, m == waiting ? afterF : ready, cost+89, r, k, {grand,parent,0});
            } else {
                if (m == ready || m == afterF)
                    relax(s-1, ready, cost+89, r+1, k, {0,parent,grand});
                for (int a = g[0]; a; a &= a-1) {
                    int t = firstBit[a];
                    if (s & bit(t)) {
                        if (m == ready) relax(s-1-bit(t), ready, cost+55, r+1, k, {t,0,parent});
                    } else if (m != afterS) {
                        relax(s-1+bit(t), m == waiting ? afterS : ready, cost+55, r, k,
                              {parent,0,t});
                    }
                }
            }
            for (int active = s; active; active &= active-1) {
                int b = firstBit[active];
                for (int x = g[b] & s; x; x &= x-1)
                    for (int y = g[b] & ~s; y; y &= y-1) {
                        int a = firstBit[x], c = firstBit[y];
                        relax(s-bit(a)-bit(b)+bit(c), m, cost, r, k, {a,b,c});
                    }
            }
        }
    }
}

long long jumps = 0;
bool replay(const Graph& g, int target) {
    int k = key(target, ready);
    Label last = labels[k];
    if (last.price > cap(target & 1) || last.outgoing > n) return false;
    vector<Move> moves;
    while (labels[k].previous != -1) {
        moves.push_back(labels[k].move);
        check(moves.size() < labels.size(), "cyclic predecessor chain");
        k = labels[k].previous;
    }
    int s = k/4, holes = full ^ s;
    check(!holes || !(holes & (holes-1)), "initial position");
    auto adj = [&](int a, int b) {
        if (a > b) swap(a, b);
        if (b == grand) return a == parent;
        if (b == parent) return a == 0;
        return (g[a] & bit(b)) != 0;
    };
    int charge = 0, out = 0;
    string word;
    reverse(moves.begin(), moves.end());
    for (auto [a,b,c] : moves) {
        check(a != c && adj(a,b) && adj(b,c), "jump edges");
        int take = bit(a) | bit(b);
        // Only the two external bits may be reset before a jump.
        int board = s | (take & ~full);
        check((board & take) == take && !(board & bit(c)), "jump occupancy");
        s = ((board & ~take) | bit(c)) & full;
        if (a >= n || c >= n) {
            word += a == grand ? 'F' : a == parent ? 'S' : c == grand ? 'E' : 'R';
            charge += b == parent ? 89 : 55;
            if (c >= n) ++out;
        }
        ++jumps;
    }
    string head = word.substr(0,2);
    check(!holes || head == "FS" || head == "SF" || head == "FF" || head == "FE",
          "prefix from an internal hole");
    check(s == target && independent(g,s), "target");
    check(charge == last.price && out == last.outgoing, "weight");
    return true;
}

string describe(const Tree& t, int target) {
    Tree path;
    for (int i = -1; i < n-1; ++i) path.push_back(i);
    Tree fork = path;
    fork[10] = 7;
    check(t == path || t == fork, "unexpected rooted tree");
    string answer = t == path ? "path " : "fork ";
    for (int v = 0; v < n; ++v) answer += (target & bit(v)) ? '1' : '0';
    return answer;
}
} // namespace

int main() {
    for (int i = 2; i <= full; i += 2) firstBit[i] = firstBit[i/2]+1;
    vector<Tree> pool;
    for (int size = 1; size < n; ++size) {
        auto trees = grow(size, pool);
        pool.insert(pool.end(), trees.begin(), trees.end());
    }
    auto all = grow(n, pool);
    set<string> exceptions, exchanges;
    int targets = 0, chords = 0;
    for (const Tree& t : all) {
        Graph g{};
        int leaves = full;
        for (int v = 1; v < n; ++v) {
            edge(g, t[v], v);
            leaves &= ~bit(t[v]);
        }
        solve(g);
        vector<int> missing;
        for (int s = leaves; s <= full; ++s) {
            if ((s & leaves) != leaves || !independent(g,s)) continue;
            ++targets;
            if (!replay(g,s)) missing.push_back(s);
        }
        for (int s : missing) {
            string name = describe(t,s);
            check(exceptions.insert(name).second, "duplicate tree and target");
            for (int a = 0; a < n; ++a) for (int b = 0; b < a; ++b) {
                if (g[a] & bit(b)) continue;
                auto h = g;
                edge(h, a, b);
                if (!independent(h,s)) continue;
                ++chords;
                solve(h);
                if (!replay(h,s)) {
                    check(a == 11 && b == 8 && (s >> 8) == 10, "unexpected chord");
                    int alt = (s ^ bit(9) ^ bit(11)) | bit(8) | bit(10);
                    check(replay(h,alt), "exchange failed");
                    check(exchanges.insert(name).second, "duplicate exchange");
                }
            }
        }
    }
    check(exceptions == set<string>{"path 010101010001", "path 001010100101",
          "path 101010100101", "fork 010101010101"}, "exception list");
    check(exchanges == set<string>{"path 001010100101", "path 101010100101"}, "exchange list");
    check(all.size() == 4766 && targets == 34821 && chords == 170, "counts");
    for (const auto& s : exceptions) cout << s << (exchanges.count(s) ? " switch 8-11" : "") << '\n';
    cout << "trees " << all.size() << " targets " << targets << " chords " << chords
         << " exchanges " << exchanges.size() << " jumps " << jumps << '\n';
}
