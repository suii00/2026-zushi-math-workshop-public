// Closed lower bounds for the component game with disjoint pairs of neighbours.
// The 17-word synchronization is adapted from check_tree_cost.cpp.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error "Assertions are required to check the closed families."
#endif

namespace {
using namespace std;
const array<string,17> words = {
    "", "D", "U", "DC", "DD", "DL", "DU", "UC",
    "UD", "UL", "DLC", "UCC", "UCD", "UCL", "UCU", "UCUC", "DUC"
};
constexpr int W=17, N=22, missing=-1000000;
array<int,W> fee;
#ifdef CHECK_CLIQUE_LINKS
constexpr int multiplier=5, cap=8;
#else
constexpr int multiplier=13, cap=40;
#endif

// Insert a two-letter identity just before or after a visible letter,
// or at the packed start. Interior jumps between letters are unchanged.
set<string> expand(string w, size_t limit) {
    set<string> all;
    vector<string> todo{w};
    while (!todo.empty()) {
        string a = todo.back();
        todo.pop_back();
        if (!all.insert(a).second || a.size()+2 > limit) continue;
        for (size_t i = 0; i <= a.size(); ++i) {
            auto insert_loop = [&](bool full) {
                todo.push_back(a.substr(0,i)+(full ? "DC" : "CD")+a.substr(i));
            };
            insert_loop(i == 0 || a[i-1] == 'C');
            if (i < a.size()) insert_loop(a[i] != 'C');
        }
    }
    return all;
}

using Triple = array<int,3>; // output, A, B
using Double = array<int,5>; // output, A1,A2, B1,B2
vector<Triple> single_rules;
vector<Double> double_rules;

// Attach B's root as a child to A's root.  Each operation of B must
// be synchronized, while A may also address the new exterior.
void join(const string &a, const string &b, string c, int i, int j,
          set<Triple> &rules) {
    if (a.size() < b.size() || c.size()+a.size()-b.size() > 4) return;
    if (b.empty()) {
        c += a;
        auto it = find(words.begin(), words.end(), c);
        if (it != words.end())
            rules.insert({static_cast<int>(it-words.begin()), i, j});
        return;
    }
    join(a.substr(1),b,c+a[0],i,j,rules);
    const string pair = a.substr(0,1)+b[0];
    if (pair == "DD") c += 'U';
    else if (pair == "DC") c += 'L';
    else if (pair != "CU" && pair != "DL" && pair != "LD" && pair != "UC") return;
    join(a.substr(1),b.substr(1),c,i,j,rules);
}

void build_rules() {
    vector<set<string>> left(W), right(W);
    for (int i = 0; i < W; ++i) {
        left[i] = expand(words[i],10);
        right[i] = expand(words[i],6);
        for (char letter : words[i])
            fee[i] += letter == 'U' ? -multiplier : letter == 'D' ? 0 : multiplier;
    }
    set<Triple> rules;
    for (int i = 0; i < W; ++i) for (int j = 0; j < W; ++j)
        for (auto &a : left[i]) for (auto &b : right[j])
            join(a,b,"",i,j,rules);

    single_rules.assign(rules.begin(),rules.end());
}

const array<pair<int,int>,N-W> slots = {{
    {1,2}, {1,7}, {1,14}, {2,4}, {2,5}
}};

void build_pairs() {
    map<pair<int,int>,int> id;
    for (int k=W; k<N; ++k) id[slots[k-W]]=k;
    auto rep = [&](int i, int j) -> pair<int,int> {
        auto it = id.find(minmax(i,j));
        if (it==id.end()) return minmax(i,j);
        return {it->second,-1};
    };
    for (int k=0; k<N; ++k) {
        auto [i,j] = k<W ? pair{k,k} : slots[k-W];
        for (auto [a,b,c]:single_rules) if (a==i)
            for (auto [d,e,f]:single_rules) if (d==j) {
                auto [g,h] = rep(b,e);
                auto [u,v] = rep(c,f);
                if (h<0 || v<0) double_rules.push_back({k,g,h,u,v});
            }
    }
}

using Table = array<int,N>;
int ceil_half(int p) { return (p+(p>0))/2; }

Table add(const Table& x, const Table& y) {
    Table z;
    z.fill(missing);
    for (auto [k,i,j]:single_rules) {
        if (x[i]==missing || y[j]==missing) continue;
        z[k]=max(z[k],x[i]+y[j]);
    }
    for (auto [k,a,b,c,d]:double_rules) {
        if (x[a]==missing || (b>=0 && x[b]==missing) ||
            y[c]==missing || (d>=0 && y[d]==missing)) continue;
        int p=x[a]+(b<0?0:x[b])+y[c]+(d<0?0:y[d]);
        z[k]=max(z[k],k<W?ceil_half(p):p);
    }
    for (int k=W; k<N; ++k) {
        auto [i,j]=slots[k-W];
        if (z[i]!=missing && z[j]!=missing) z[k]=max(z[k],z[i]+z[j]);
    }
    for (int k=0; k<N; ++k) {
        int lim=k<W?cap:2*cap;
        z[k]=z[k]<-2*lim?missing:min(z[k],lim);
    }
    return z;
}
bool weak(const Table& x, const Table& y) {
    for (int k=0; k<N; ++k) if (x[k]>y[k]) return false;
    return true;
}
int score(const Table& t) {
    int r=missing;
    for (int k=0; k<W; ++k) if (t[k]!=missing) r=max(r,t[k]-fee[k]);
    for (int k=W; k<N; ++k) if (t[k]!=missing) {
        auto [i,j]=slots[k-W];
        r=max(r,ceil_half(t[k]-fee[i]-fee[j]));
    }
    return r;
}

#ifdef CHECK_CLIQUE_LINKS
}
#else
enum State { B0, B1, B2, I0, I1 };
const array<Triple,11> arcs = {{
    {B0,I0,B1}, {B1,I0,B2}, {B2,I0,B2},
    {I0,B1,I1}, {I0,B2,I1}, {I0,B2,I0}, {I1,B2,I1},
    {B1,B2,B1}, {B2,B2,B2}, {B1,I1,B1}, {B2,I1,B2}
}};
Table leaf(int state) {
    Table t;
    t.fill(missing);
    if (state==B0) t[1]=7;
    else {
        assert(state==I0);
        t[0]=t[3]=0;
        t[1]=-13;
    }
    return t;
}
using Bag = map<Table,int>;
using Family = array<Bag,5>;
bool covered(const Bag& ls, const Table& z) {
    return any_of(ls.begin(),ls.end(),[&](const auto& t){return weak(t.first,z);});
}

Family find_family() {
    Family lists;
    for (int c:{B0,I0}) lists[c][leaf(c)]=0;
    for (int step=1;;++step) {
        auto prev=lists;
        for (auto [a,b,c]:arcs)
            for (const auto& [u,i]:prev[a]) for (const auto& [v,j]:prev[b]) {
                if (max(i,j)<step-1) continue;
                Table z=add(u,v);
                auto& ls=lists[c];
                if (covered(ls,z)) continue;
                for (auto it=ls.begin(); it!=ls.end();) {
                    if (weak(z,it->first)) it=ls.erase(it);
                    else ++it;
                }
                ls[z]=step;
            }
        if (prev==lists) return lists;
    }
}
void verify(const Family& lists) {
    for (int c:{B0,I0}) assert(covered(lists[c],leaf(c)));
    for (int c=0; c<5; ++c) {
        int r=1000000;
        for (const auto& row:lists[c]) r=min(r,score(row.first));
        cout << "state " << c << " tables " << lists[c].size() << " min " << r << '\n';
        if (c==B2) assert(r>=7);
        if (c==I1) assert(r>=1);
    }
    int pairs=0;
    for (auto [a,b,c]:arcs)
        for (const auto& x:lists[a]) for (const auto& y:lists[b]) {
            ++pairs;
            assert(covered(lists[c],add(x.first,y.first)));
        }
    cout << "ordered pairs " << pairs << '\n';
}
}

int main() {
    build_rules();
    build_pairs();
    cout << "rules " << single_rules.size() << ' ' << double_rules.size() << '\n';
    verify(find_family());
}
#endif
