// Lower bound for the largest free-hole deficit. See FreeLower.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <deque>
#include <iostream>
#include <functional>
#include <queue>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Assertions are required
#endif

namespace {
using namespace std;
using Edges = vector<pair<int,int>>;
enum Kind { Arm, Tree, Hole };
struct Child { int joint; Kind kind; };
struct Step {
    int take, put, cost, i = -1;
    char op = 0;
    int j = -1;
};
vector<Step> jumps(int n, const Edges &edges) {
    vector<vector<int>> adj(n);
    for (auto [x,y] : edges) {
        adj[x].push_back(y);
        adj[y].push_back(x);
    }
    vector<Step> result;
    for (int i = 0; i < n; ++i)
        for (int a : adj[i]) for (int b : adj[i]) if (a != b)
            result.push_back({(1<<a)|(1<<i),1<<b,1});
    return result;
}

// One initial hole in an arm. Require a first exterior letter C or L.
// E = beta - 2(n-1) + 2O + D + 3U.
void exceptional(int n, const Edges &e, int beta) {
    auto a = jumps(n,e);
    a.push_back({0,1,0,0,'C'});
    a.push_back({1,0,1,0,'D'});
    a.push_back({3,0,3,0,'U'});
    a.push_back({1,2,0,0,'L'});
    const int full = (1<<n)-1;
    using Node = tuple<int,int,int>;
    priority_queue<Node,vector<Node>,greater<Node>> heap;
    vector<array<bool,2>> seen(1<<n);
    for (int i = 0; i < n; ++i) heap.emplace(0,full^(1<<i),0);
    int best = 10000;
    while (!heap.empty()) {
        auto [cost,m,used] = heap.top();
        heap.pop();
        if (seen[m][used]) continue;
        seen[m][used] = true;
        if (used && none_of(e.begin(),e.end(),[&](auto p){
                return (m >> p.first) & (m >> p.second) & 1;
            })) best = min(best,cost+beta-2*(n-1));
        for (auto [take,put,w,i,op,j] : a) {
            if ((take&m) != take || (put&m)) continue;
            if (!used && (op == 'D' || op == 'U')) continue;
            heap.emplace(cost+(op ? w : 2),m^take^put,used || op != 0);
        }
    }
    cout << "arm " << n << " min " << best << '\n';
    assert(best >= 1);
}

// Same terminal inequalities as TreeOptimal, with direct finite automata.
// Transition columns C,D,U,L. State zero always means the empty word.
constexpr int count_q[] = {8,13,3};
constexpr int arm_next[8][4] = {
    {-1,1,2,-1}, {3,6,6,4}, {5,6,6,7}, {7,6,6,7},
    {7,6,6,7}, {7,6,6,7}, {6,7,7,6}, {7,6,6,7}
};
// Arm: D,U,DC,DL,UC, other even, other odd.
// Tree: D,U,DU,UD, then parity + 2*[U present] + 4*[L present].
constexpr int tree_next[13][4] = {
    {-1,1,2,-1}, {6,5,3,10}, {8,4,7,12}, {7,8,8,11},
    {7,8,8,11}, {5,6,8,9}, {6,5,7,10}, {7,8,8,11}, {8,7,7,12},
    {9,10,12,9}, {10,9,11,10}, {11,12,12,11}, {12,11,11,12}
};
constexpr int hole_next[3][4] = {{1,-1,-1,1},{1,2,2,1},{2,1,1,2}};
int advance_q(Kind k, int state, char operation) {
    int c = operation == 'C' ? 0 : operation == 'D' ? 1 : operation == 'U' ? 2 : 3;
    assert(c < 3 || operation == 'L');
    return k == Tree ? tree_next[state][c] :
           k == Arm ? arm_next[state][c] : hole_next[state][c];
}
int lower(Kind k, int q, bool empty) {
    assert(q);
    // Minimum E with unrestricted root, and with empty root.
    constexpr int arm[8][2] = {{0,0},{0,0},{0,0},{0,2},{0,0},{0,2},{1,1},{2,2}};
    constexpr int tree[13][2] = {
        {0,0},{0,2},{2,2},{1,1},{1,1},{1,1},{2,2},{3,3},
        {2,2},{1,1},{0,0},{3,3},{2,2}
    };
    if (k == Hole) return q;
    return k == Arm ? arm[q][empty] : tree[q][empty];
}

using Digits = array<int,5>;
void prove(const string &label, int n, const Edges &edges,
           const vector<Child> &children, vector<int> initial_holes, int b) {
    const int count = static_cast<int>(children.size());
    assert(count <= 5);
    auto ops = jumps(n,edges);
    int total = 1<<n;
    for (int i = 0; i < count; ++i) {
        auto [j,k] = children[i];
        total *= count_q[k];
        const int bit = 1<<j;
        ops.push_back({0,bit,0,i,'U'});
        ops.push_back({bit,0,1,i,'L'});
        for (auto [x,y] : edges) if (x == j || y == j) {
            int v = 1<<(x+y-j);
            ops.push_back({bit|v,0,0,i,'C'});
            ops.push_back({bit,v,1,i,'D'});
        }
        for (int u = 0; u < count; ++u) if (u != i && children[u].joint == j)
            ops.push_back({bit,0,0,i,'D',u});
    }
    // Keep every label distinct, including identical arms and extra leaves.
    auto index = [&](int mask, const Digits &a) {
        for (int i = 0; i < count; ++i) mask = mask*count_q[children[i].kind]+a[i];
        return mask;
    };
    const int full = (1<<n)-1;
    const int start_pegs = n-(!initial_holes.empty());
    if (initial_holes.empty()) initial_holes.push_back(-1);
    const int bound = 2*n+3;
    vector<unsigned char> dist(total,bound);
    deque<pair<int,int>> todo;
    for (int h : initial_holes) {
        int j = index(h < 0 ? full : full^(1<<h),{});
        dist[j] = 0;
        todo.emplace_back(j,0);
    }
    int visited = 0, best = 10000;
    while (!todo.empty()) {
        auto [id,d] = todo.front();
        todo.pop_front();
        if (dist[id] != d) continue;
        ++visited;
        Digits a{};
        int m = id;
        for (int i = count-1; i >= 0; --i) {
            int width = count_q[children[i].kind];
            a[i] = m%width;
            m /= width;
        }
        if (none_of(edges.begin(),edges.end(),[&](auto p){
                return (m >> p.first) & (m >> p.second) & 1;
            }) && find(a.begin(),a.begin()+count,0) == a.begin()+count) {
            int v = b-start_pegs-popcount(static_cast<unsigned>(m))+d;
            for (int i = 0; i < count; ++i)
                v += lower(children[i].kind,a[i],(m >> children[i].joint) & 1);
            best = min(best,v);
        }
        for (auto [take,put,c,i,op,j] : ops) {
            if ((m&take) != take || (m&put)) continue;
            auto t = a;
            if (i >= 0 && (t[i] = advance_q(children[i].kind,a[i],op)) < 0) continue;
            if (j >= 0 && (t[j] = advance_q(children[j].kind,a[j],'C')) < 0) continue;
            int succ = index(m^take^put,t);
            if (d+c >= dist[succ]) continue;
            dist[succ] = d+c;
            if (c) todo.emplace_back(succ,d+c);
            else todo.emplace_front(succ,d);
        }
    }
    cout << label << ' ' << visited << " min " << best << '\n';
    assert(best >= 3 && best < 10000);
}
}

int main() {
    exceptional(3,{{0,1},{1,2}},3);
    exceptional(8,{{0,1},{1,2},{2,3},{3,4},{1,5},{5,6},{6,7}},7);
    prove("centre",1,{},{{0,Tree},{0,Tree},{0,Tree}},{0},0);
    prove("link",6,{{0,1},{1,2},{2,3},{3,4},{2,5}},
          {{0,Tree},{0,Tree},{4,Tree},{4,Tree}},{1,2,3,5},3);
    for (int t = 0; t <= 5; ++t) {
        Edges edges{{0,1},{1,2}};
        vector<int> holes{1,2};
        for (int i = 0; i < t; ++i) {
            edges.emplace_back(2,3+i);
            holes.push_back(3+i);
        }
        vector<Child> children{{0,Tree},{0,Tree},{2,Arm},{2,Arm},{2,Arm}};
        prove("base"+to_string(t),3+t,edges,children,holes,2+2*t);
        children.back().kind = Hole;
        prove("inside"+to_string(t),3+t,edges,children,{},2+2*t);
    }
}
