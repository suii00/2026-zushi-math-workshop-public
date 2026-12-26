// A terminal subset of some maximum independent set on any rooted tree.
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
constexpr int W=17, N=31, missing=-1000000;
constexpr int cap=4;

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
    }
    set<Triple> rules;
    for (int i = 0; i < W; ++i) for (int j = 0; j < W; ++j)
        for (auto &a : left[i]) for (auto &b : right[j])
            join(a,b,"",i,j,rules);

    single_rules.assign(rules.begin(),rules.end());
}

const array<pair<int,int>,N-W> slots = {{
    {1,2}, {1,6}, {1,7}, {1,8}, {1,14}, {1,16}, {2,4},
    {2,5}, {2,6}, {2,8}, {2,9}, {3,4}, {4,7}, {13,14}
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

Table add(const Table& x, const Table& y, int bonus) {
    Table z;
    z.fill(missing);
    for (auto [k,i,j]:single_rules) {
        if (x[i]==missing || y[j]==missing) continue;
        z[k]=max(z[k],x[i]+y[j]+bonus);
    }
    for (auto [k,a,b,c,d]:double_rules) {
        if (x[a]==missing || (b>=0 && x[b]==missing) ||
            y[c]==missing || (d>=0 && y[d]==missing)) continue;
        int p=2*bonus+x[a]+(b<0?0:x[b])+y[c]+(d<0?0:y[d]);
        z[k]=max(z[k],k<W?ceil_half(p):p);
    }
    return z;
}

void clip(Table& z) {
    for (int k=W; k<N; ++k) {
        auto [i,j]=slots[k-W];
        if (z[i]!=missing && z[j]!=missing) z[k]=max(z[k],z[i]+z[j]);
    }
    for (int k=0; k<N; ++k) {
        int lim=k<W?cap:2*cap;
        z[k]=z[k]<-2*lim?missing:min(z[k],lim);
    }
}
bool weak(const Table& x, const Table& y) {
    for (int k=0; k<N; ++k) if (x[k]>y[k]) return false;
    return true;
}
// Both maxima are scored using alpha of the whole tree. In zero,
// the containing independent set maximizes size after deleting the root.
struct State {
    bool singleton, forced;
    Table zero, free;
    bool le(const State& other) const {
        return singleton==other.singleton && forced==other.forced &&
            weak(zero,other.zero) && weak(free,other.free);
    }
};

State vertex() {
    State q{true,true,{},{}};
    q.zero.fill(missing);
    q.zero[1]=-3;
    q.free=q.zero;
    q.free[0]=q.free[3]=1;
    clip(q.zero);
    clip(q.free);
    return q;
}

State merge(const State& a, const State& b) {
    int bonus=a.forced && b.forced ? 4 : 0;
    // Forbid the left root to get zero. Use either forbidden root
    // for free, whenever this loses precisely the unavoidable deficit.
    State z{false,a.forced && !b.forced,add(a.zero,b.free,bonus),{}};
    z.free.fill(missing);
    if (!a.forced || b.forced) z.free=z.zero;
    if (!b.forced || a.forced) {
        Table t=add(a.free,b.zero,bonus);
        for(int i=0;i<N;i++) z.free[i]=max(z.free[i],t[i]);
    }
    clip(z.zero);
    clip(z.free);
    return z;
}
struct Record {
    State state;
    int generation;
};
using Family=vector<Record>;

bool covers(const Family& pool, const State& s) {
    return any_of(pool.begin(),pool.end(),[&](auto& r){return r.state.le(s);});
}

bool store(Family& pool, const State& s, int gen) {
    if(covers(pool,s)) return false;
    erase_if(pool,[&](auto& r){return s.le(r.state);});
    pool.push_back({s,gen});
    return true;
}

Family initialize(){
    Family pool;
    State v=vertex(),t=v;
    while(store(pool,t,0)) t=merge(t,v);
    return pool;
}

Family generate(Family pool) {
    for(int gen=1;;gen++) {
        bool changed=false;
        Family prev=pool;
        for(auto& a:prev) for(auto& b:prev) {
            if(b.state.singleton || max(a.generation,b.generation)<gen-1) continue;
            changed |= store(pool,merge(a.state,b.state),gen);
        }
        if (!changed) return pool;
        assert(gen<60);
    }
}

} // namespace
int main(){
    build_rules();
    build_pairs();
    Family stars=initialize(), all=generate(stars);
    cout<<"rules "<<single_rules.size()<<" and "<<double_rules.size()
        <<", stars "<<stars.size()<<", trees "<<all.size()<<endl;
    assert(covers(stars,vertex()));
    for(auto& a:stars) {
        assert(covers(stars,merge(a.state,vertex())));
        assert(covers(all,a.state));
    }
    int count=0;
    assert(single_rules.size()==294 && double_rules.size()==2710);
    assert(stars.size()==3 && all.size()==336);
    assert(slots[0]==make_pair(1,2));
    int individual=0, joint=0;
    for(auto& a:all) {
        const Table& z=a.state.free;
        if (a.state.singleton) {
            assert(z[0]>=1);
        } else if (z[1]>=1 || z[2]>=-1) {
            ++individual;
        } else {
            // Both attainable maxima are congruent to n mod 4.
            // D <= 0 and U <= -2 simultaneously would imply sum <= -4.
            assert(z[W]>=-3);
            ++joint;
        }
        for(auto& b:all) if(!b.state.singleton) {
            assert(covers(all,merge(a.state,b.state)));
            ++count;
        }
    }
    cout<<"verified joins "<<count<<endl;
    assert(count==112560);
    cout<<"individual "<<individual<<", joint "<<joint<<endl;
}
