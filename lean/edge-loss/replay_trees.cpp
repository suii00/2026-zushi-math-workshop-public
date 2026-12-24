// Direct finite proof of the base cases for TreeWords.md. C++17.
// Every transition is a jump on the tree with two external neighbours.
// No types, child orders or recursive procedures for solving a tree.
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

using Graph = vector<vector<int>>;
constexpr int limit = 12;
int fib[limit+1] = {0,1};
int bit(int i) { return 1 << i; }

Graph decode(const string& code) {
    Graph g;
    vector<int> stack;
    for (char c : code) {
        if (c == ')') { stack.pop_back(); continue; }
        int v = int(g.size());
        g.emplace_back();
        if (!stack.empty()) {
            g[v].push_back(stack.back());
            g[stack.back()].push_back(v);
        }
        stack.push_back(v);
    }
    return g;
}

string encode(const Graph& g, int v, int parent, int extra) {
    vector<string> parts;
    if (v == extra) parts.emplace_back("()");
    for (int w : g[v]) if (w != parent) parts.push_back(encode(g,w,v,extra));
    sort(parts.begin(), parts.end());
    string code = "(";
    for (auto& s : parts) code += s;
    return code + ")";
}

struct Cost {
    int l, b, out;
    bool covers(Cost other) const {
        return l <= other.l && b <= other.b && out <= other.out;
    }
};
struct State { int mask, stage; Cost cost; };
struct Jump { int take, land; char kind; };

long long verify(const Graph& tree, bool alternative) {
    const int n = int(tree.size()), full = bit(n)-1, p = n, g = n+1;
    Graph adj = tree;
    adj[0].push_back(p);
    adj.push_back({0,g});
    adj.push_back({p});
    vector<Jump> jumps;
    int leaves = 0;
    for (int y = 0; y <= p; ++y) {
        if (y < n && adj[y].size() == 1) leaves |= bit(y);
        for (int x : adj[y]) for (int z : adj[y]) if (x != z) {
            char kind = x == g ? 'F' : x == p ? 'S' :
                        z == g ? 'E' : z == p ? 'R' : '-';
            jumps.push_back({(bit(x)|bit(y)) & full, bit(z) & full, kind});
        }
    }
    vector<bool> wanted(full+1);
    int todo = 0;
    for (int s = leaves; s <= full; ++s) {
        if ((s & leaves) != leaves) continue;
        bool independent = true;
        for (int x = 0; x < n; ++x) if (s & bit(x))
            for (int y : tree[x]) if (s & bit(y)) independent = false;
        if (independent) { wanted[s] = true; ++todo; }
    }
    const int original = todo;
    auto fits = [&](Cost a, int z) {
        if (a.out > n) return false;
        if (alternative && n == 12)
            return a.l <= fib[n-6]+z && a.b <= fib[n-7]+1-z;
        if ((alternative || n <= 7) && (5*a.l > 3*n || a.l+a.b > n)) return false;
        if (alternative) return true;
        if (n <= 11 && (a.l > 2*n || 2*(a.l+a.b) > 7*n)) return false;
        return a.l <= fib[n] && a.b <= fib[n-1];
    };
    // 0 = full start or accepted prefix. 1 = awaiting the first letter,
    // 2 = just F, 3 = just S. Between requests the two exterior sites
    // can be reset to the occupations needed for the next jump.
    vector<array<vector<Cost>,4>> labels(full+1);
    vector<State> queue;
    auto add = [&](int mask, int stage, Cost c) {
        if (!fits(c,0) && !fits(c,1)) return;
        auto& prev = labels[mask][stage];
        for (Cost old : prev) if (old.covers(c)) return;
        prev.push_back(c);
        queue.push_back({mask,stage,c});
        if (stage == 0 && wanted[mask] && fits(c,mask & 1)) {
            wanted[mask] = false;
            --todo;
        }
    };
    add(full,0,{0,0,0});
    if (alternative) for (int i = 0; i < n; ++i) add(full^bit(i),1,{0,0,0});
    for (size_t i = 0; todo && i < queue.size(); ++i) {
        auto [s,stage,c] = queue[i];
        for (auto [take,land,k] : jumps) {
            if ((s & take) != take || (s & land)) continue;
            int next = stage;
            if (k != '-') {
                if (stage == 1) {
                    if (k != 'F' && k != 'S') continue;
                    next = k == 'F' ? 2 : 3;
                } else if (stage == 2 || stage == 3) {
                    if (k == 'R' || (stage == 3 && k != 'F')) continue;
                    next = 0;
                }
            }
            add(s ^ take ^ land, next, {c.l+(k=='F'||k=='E'),
                c.b+(k=='S'||k=='R'), c.out+(k=='E'||k=='R')});
        }
    }
    if (todo || !original) throw runtime_error("missing target");
    return original;
}

int main() {
    for (int i = 2; i <= limit; ++i) fib[i] = fib[i-1] + fib[i-2];
    set<string> codes{"()"};
    for (int n = 1; n <= limit; ++n) {
        long long count = 0;
        set<string> next;
        for (const auto& s : codes) {
            auto tree = decode(s);
            count += verify(tree,false);
            if (n >= 8) verify(tree,true);
            if (n < limit) for (int i = 0; i < n; ++i)
                next.insert(encode(tree,0,-1,i));
        }
        cout << n << " trees " << codes.size() << " targets " << count << endl;
        codes.swap(next);
    }
}
