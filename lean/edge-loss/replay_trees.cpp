// Direct finite proof of the base cases for TreeWords.md. C++17.
// Every transition is a jump on the tree with two external neighbours.
// No types, child orders or recursive procedures for solving a tree.
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdlib>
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
struct State { int mask, stage; Cost cost; int parent, move; };
struct Jump { int take, land; char kind; int x, y, z; };

struct Transcript { int hole; string moves; };

// Recover a witness only after the search has reached a target.
// A hole equal to n means the initial board was full.
Transcript recover(int n, const vector<State>& q, const vector<Jump>& jumps) {
    vector<int> path;
    int id = int(q.size()) - 1;
    while (q[id].parent != -1) {
        path.push_back(q[id].move);
        id = q[id].parent;
    }
    int hole = 0;
    while (hole < n && (q[id].mask & bit(hole))) ++hole;
    string moves;
    for (auto it = path.rbegin(); it != path.rend(); ++it) {
        const Jump& j = jumps[*it];
        if (j.kind == '-') {
            moves += 'J';
            for (int v : {j.x, j.y, j.z}) moves += char('a' + v);
        } else {
            moves += j.kind;
            if (j.kind == 'S') moves += char('a' + j.z);
            if (j.kind == 'R') moves += char('a' + j.x);
        }
    }
    return {hole, moves.empty() ? "-" : moves};
}

template<class Predicate>
int explore(const Graph& tree, bool alternative, bool keep_leaves, int target,
            Predicate fits, vector<int>& missing,
            vector<Transcript>* proofs = nullptr) {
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
            jumps.push_back({(bit(x)|bit(y)) & full, bit(z) & full, kind, x, y, z});
        }
    }
    vector<bool> wanted(full+1);
    int todo = 0;
    for (int s = 0; s <= full; ++s) {
        if (target != -1 && s != target) continue;
        if (keep_leaves && (s & leaves) != leaves) continue;
        bool independent = true;
        for (int x = 0; x < n; ++x) if (s & bit(x))
            for (int y : tree[x]) if (s & bit(y)) independent = false;
        if (independent) { wanted[s] = true; ++todo; }
    }
    const int original = todo;
    // 0 = full start or accepted prefix. 1 = awaiting the first letter,
    // 2 = just F, 3 = just S. Between requests the two exterior sites
    // can be reset to the occupations needed for the next jump.
    vector<array<vector<Cost>,4>> labels(full+1);
    vector<State> queue;
    if (proofs) proofs->resize(full+1);
    auto add = [&](int mask, int stage, Cost c, int parent = -1, int move = -1) {
        if (!fits(c,0) && !fits(c,1)) return;
        auto& prev = labels[mask][stage];
        for (Cost old : prev) if (old.covers(c)) return;
        prev.push_back(c);
        queue.push_back({mask,stage,c,parent,move});
        if (stage == 0 && wanted[mask] && fits(c,mask & 1)) {
            if (proofs) (*proofs)[mask] = recover(n,queue,jumps);
            wanted[mask] = false;
            --todo;
        }
    };
    add(full,0,{0,0,0});
    if (alternative) for (int i = 0; i < n; ++i) add(full^bit(i),1,{0,0,0});
    for (size_t i = 0; todo && i < queue.size(); ++i) {
        int s = queue[i].mask, stage = queue[i].stage;
        Cost c = queue[i].cost;
        for (int j = 0; j < int(jumps.size()); ++j) {
            int take = jumps[j].take, land = jumps[j].land;
            char k = jumps[j].kind;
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
                c.b+(k=='S'||k=='R'), c.out+(k=='E'||k=='R')}, int(i), j);
        }
    }
    if (!original) throw runtime_error("no admissible target");
    for (int v = 0; v <= full; ++v) if (wanted[v]) missing.push_back(v);
    return original;
}

int verify(const Graph& tree, bool alternative, vector<Transcript>* proofs = nullptr) {
    const int n = int(tree.size());
    auto fits = [&](Cost a, int z) {
        if (a.out > n) return false;
        if (alternative && n == 12)
            return a.l <= fib[n-6]+z && a.b <= fib[n-7]+1-z;
        if ((alternative || n <= 7) && (5*a.l > 3*n || a.l+a.b > n)) return false;
        if (alternative) return true;
        if (n <= 11 && (a.l > 2*n || 2*(a.l+a.b) > 7*n)) return false;
        return a.l <= fib[n] && a.b <= fib[n-1];
    };
    vector<int> missing;
    int original = explore(tree,alternative,true,-1,fits,missing,proofs);
    if (!missing.empty()) throw runtime_error("missing target");
    return original;
}

// A strict test on all twelve-vertex trees, followed by one extra edge.
// 1.618033 < phi < 1.618034. Upper bounds are rounded outwards.
using i64 = long long;
constexpr i64 scale = 1000000, lower = 1618033, upper = 1618034;
bool cheap(Cost c, int z) {
    // W <= lambda_z + (23/25) phi^6, phi^6 = 8 phi + 5.
    return c.out <= 12 && 25*(upper*c.l+scale*c.b) <=
        25*(z ? lower : scale)+23*(8*lower+5*scale);
}

string path_code(int n) { return string(n,'(')+string(n,')'); }
string fork_code(int n) { return string(n-4,'(')+"(())(())"+string(n-4,')'); }

void strict_test(const string& code, const Graph& tree) {
    vector<int> missing;
    explore(tree,true,true,-1,cheap,missing);
    for (int v : missing) {
        string mask;
        for (int i=0; i<12; ++i) mask += (v & bit(i)) ? '1' : '0';
        cout << "exception " << code << " " << mask << endl;
        bool path = code == path_code(12);
        if (!(path && (mask == "010101010001" || mask == "001010100101"
                    || mask == "101010100101")) &&
            !(code == fork_code(12) && mask == "010101010101"))
            throw runtime_error("unexpected exception");
        for (int i=0; i<12; ++i) for (int j=i+1; j<12; ++j) {
            if (find(tree[i].begin(),tree[i].end(),j) != tree[i].end()) continue;
            if ((v & bit(i)) && (v & bit(j))) continue;
            Graph extra = tree;
            extra[i].push_back(j);
            extra[j].push_back(i);
            vector<int> bad;
            explore(extra,true,false,v,cheap,bad);
            if (bad.empty()) continue;
            if (!path || i != 8 || j != 11 || mask == "010101010001")
                throw runtime_error("unexpected edge");
            int alt = v ^ (15 << 8);
            bad.clear();
            explore(extra,true,false,alt,cheap,bad);
            if (!bad.empty()) throw runtime_error("replacement failed");
            cout << "switched pair " << i << " " << j << endl;
        }
    }
}

void small_branches() {
    // The first two rows are for an arbitrary independent path target.
    // The next two rows cover a path or fork including all its leaves.
    const int caps[4][13] = {
        {0,2,3,4,6,6,9,13,20,31,49,78,125},
        {0,2,3,4,4,5,5,6,6,9,13,20,31},
        {0,0,2,3,4,6,6,9,13,20,31,49,78},
        {0,0,2,3,3,4,4,5,6,6,9,13,20}
    };
    for (int n=1; n<=12; ++n) for (int row=0; row<4; ++row) {
        auto ok = [&](Cost c, int) {
            return c.out <= n && upper*c.l+scale*c.b <= scale*caps[row][n];
        };
        vector<int> bad;
        explore(decode(path_code(n)),row%2,row>=2,-1,ok,bad);
        if (row>=2 && n>=5) explore(decode(fork_code(n)),row%2,true,-1,ok,bad);
        if (!bad.empty()) throw runtime_error("branch bound");
    }
    for (int a=1; a<=12; ++a) for (int b=1; b<=12; ++b) if (a+b>=12) {
        for (int row : {0,2}) {
            if (row==0 ? abs(a-b)>1 : b<2) continue;
            int w = min(caps[1][a]+caps[row][b],caps[0][a]+caps[row+1][b]);
            int cap = 16;
            for (int i=12; i<a+b; ++i) cap = 8*cap/5;
            if (w > cap) throw runtime_error("branch sum");
        }
    }
    cout << "branch bounds OK" << endl;
}

void emit(const string& code, const Graph& tree) {
    vector<Transcript> full, alt;
    int n = int(tree.size());
    verify(tree,false,&full);
    if (n >= 8) verify(tree,true,&alt);
    for (int t = 0; t < int(full.size()); ++t) {
        if (full[t].moves.empty()) continue;
        const auto& other = n >= 8 ? alt[t] : full[t];
        if (full[t].hole != n || other.moves.empty()) throw runtime_error("incomplete transcript");
        cout << code << ' ' << t << ' ' << other.hole << ' ' << full[t].moves
             << ' ' << other.moves << '\n';
    }
}

#include "check_four.hpp"

int main(int argc, char** argv) {
    if (argc == 2 && string(argv[1]) == "--four") return four::run();
    bool certificates = argc == 2 && string(argv[1]) == "--certificates";
    if (argc != 1 && !certificates) throw runtime_error("expected --certificates, --four or no argument");
    if (!certificates) small_branches();
    for (int i = 2; i <= limit; ++i) fib[i] = fib[i-1] + fib[i-2];
    set<string> codes{"()"};
    for (int n = 1; n <= limit; ++n) {
        long long count = 0;
        set<string> next;
        for (const auto& s : codes) {
            auto tree = decode(s);
            if (certificates) {
                emit(s,tree);
            } else {
                count += verify(tree,false);
                if (n >= 8) verify(tree,true);
                if (n == 12) strict_test(s,tree);
            }
            if (n < limit) for (int i = 0; i < n; ++i)
                next.insert(encode(tree,0,-1,i));
        }
        if (!certificates) cout << n << " trees " << codes.size() << " targets " << count << endl;
        codes.swap(next);
    }
}
