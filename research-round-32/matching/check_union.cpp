// Union.md. Product of two plays, with the allowed final root bits as a mask.
// Word expansion and synchronization follow check_general.cpp and check_prescribed.py.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <string>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error "Assertions are required to check the closed families."
#endif

namespace {
using namespace std;
constexpr int W=11, missing=-1000;
const array<string,W> words = {
    "", "D", "U", "DC", "DD", "DL", "DU", "UC", "UL", "DDC", "DUC"
};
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
vector<Triple> single_rules;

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
        left[i] = expand(words[i],7);
        right[i] = expand(words[i],4);
    }
    set<Triple> rules;
    for (int i = 0; i < W; ++i) for (int j = 0; j < W; ++j)
        for (auto &a : left[i]) for (auto &b : right[j])
            join(a,b,"",i,j,rules);

    single_rules.assign(rules.begin(),rules.end());
}

struct Table {
    int essential = 1; // alpha(tree) - alpha(tree - root)
    array<int,4*W*W> values;
    Table() { values.fill(missing); }
    int& at(int i,int j,int mask) { return values[4*(W*i+j)+mask]; }
    int at(int i,int j,int mask) const { return values[4*(W*i+j)+mask]; }
};

bool weaker(const Table& x, const Table& y) {
    if (x.essential != y.essential) return false;
    for (size_t k=0; k<x.values.size(); ++k)
        if (x.values[k]>y.values[k]) return false;
    return true;
}

Table singleton() {
    Table t;
    for (int a=0; a<2; ++a) for (int b=0; b<2; ++b) {
        int pegs=(1-a)+2*(1-b);
        for (int mask=0; mask<4; ++mask)
            if ((mask & pegs)==pegs) t.at(a,b,mask)=pegs ? 0 : -1;
    }
    return t;
}

Table attach(const Table& x, const Table& y) {
    Table z;
    z.essential=x.essential*(1-y.essential);
    int bonus=x.essential*y.essential;
    for (auto [a,i,j]:single_rules) for (auto [b,s,t]:single_rules) {
        for (int k=0; k<4; ++k) {
            int r=x.at(i,s,k), h=y.at(j,t,3-k);
            if (r==missing || h==missing) continue;
            int p=r+h+bonus;
            if (p < -1) continue;
            for (int u=0; u<4; ++u)
                if ((k&u)==k) z.at(a,b,u)=max(z.at(a,b,u),min(1,p));
        }
    }
    return z;
}

bool covered(const vector<Table>& family, const Table& t) {
    return any_of(family.begin(),family.end(),[&](const Table& a){return weaker(a,t);});
}

vector<Table> generate() {
    vector<Table> family{singleton()};
    for (int generation=0; generation<25; ++generation) {
        auto old=family;
        bool change=false;
        for (const auto& x:old) for (const auto& y:old) {
            auto z=attach(x,y);
            if (covered(family,z)) continue;
            erase_if(family,[&](const Table& a){return weaker(z,a);});
            family.push_back(z);
            change=true;
        }
        if (!change) return family;
    }
    return {};
}

using Rules=set<pair<int,int>>;
array<Rules,3> openings() {
    // The initial move is D on the left, D on the right, or D on both.
    // Every subsequent synchronized pair must be an ordinary jump.
    array<Rules,3> starts;
    vector<set<string>> expanded;
    for (const auto& w:words) expanded.push_back(expand(w,6));
    auto jump=[](char a,char b) {
        return (a=='C' && b=='U') || (a=='U' && b=='C') ||
               (a=='D' && b=='L') || (a=='L' && b=='D');
    };
    for (int g=0; g<3; ++g) {
        const size_t l=g!=1, r=g!=0;
        for (int i=0; i<W; ++i) for (int j=0; j<W; ++j)
            for (const auto& a:expanded[i]) for (const auto& b:expanded[j]) {
                if (l && (a.empty() || a.front()!='D')) continue;
                if (r && (b.empty() || b.front()!='D')) continue;
                if (a.size()-l!=b.size()-r) continue;
                size_t k=0;
                while (k<a.size()-l && jump(a[l+k],b[r+k])) ++k;
                if (k==a.size()-l) starts[g].emplace(i,j);
            }
        assert(!starts[g].empty());
    }
    return starts;
}

int score(const Table& x,const Table& y,const Rules& first,const Rules& second) {
    int best=missing;
    for (auto [a,b]:first) for (auto [s,t]:second) for (int k=0; k<4; ++k) {
        int r=x.at(a,s,k), h=y.at(b,t,3-k);
        if (r==missing || h==missing) continue;
        best=max(best,r+h+x.essential*y.essential);
    }
    return best;
}
}

int main() {
    build_rules();
    auto starts=openings();
    auto family=generate();
    assert(covered(family,singleton()));
    array<int,3> minima={100,100,100};
    int checked=0;
    for (const auto& x:family) for (const auto& y:family) {
        assert(covered(family,attach(x,y)));
        int index=0;
        for (int i=0; i<3; ++i) for (int j=i+1; j<3; ++j) {
            int v=score(x,y,starts[i],starts[j]);
            assert(v>=0);
            minima[index]=min(minima[index],v);
            ++index;
        }
        ++checked;
    }
    cout<<"rules "<<single_rules.size()<<" openings";
    for (const auto& s:starts) cout<<" "<<s.size();
    cout<<"\ntables "<<family.size()<<" products "<<checked<<" minima";
    for (int v:minima) cout<<" "<<v;
    cout<<"\n";
}
