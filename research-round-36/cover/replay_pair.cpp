// Replay the small list left by check_pair.cpp. Only its stdout is input.
// The move search and endpoint test extend the replay in Forest.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error "Assertions are required."
#endif

namespace {
using namespace std;
using Count=uint64_t;
void add_count(Count& x) { assert(x<numeric_limits<Count>::max()); ++x; }
using Mask=uint32_t;
constexpr int limit=23;

constexpr Mask bit(int i) { assert(0<=i && i<=limit); return Mask(1)<<i; }
int at(Mask v) { assert(v); return countr_zero(v); }
Mask low(Mask v) { return v&-v; }
struct Core {
    vector<pair<int,int>> chords;
    vector<pair<Mask,vector<Mask>>> matches;
    int penalty(Mask p) const {
        int best=2;
        for(auto &[exposed,pairs]:matches) {
            int debt=bool(exposed&p);
            if(debt<best && none_of(pairs.begin(),pairs.end(),[&](Mask s){return (p&s)==s;})) {
                if(!debt) return 0;
                best=1;
            }
        }
        return best;
    }
};
enum Rule { attach, pairEdge, subdivided, closeTree, bridge };
vector<uint16_t> seen;
uint16_t tag=0;
void fresh() {
    if(tag==numeric_limits<uint16_t>::max()) {
        fill(seen.begin(),seen.end(),0);
        tag=0;
    }
    ++tag;
}

struct Board {
    array<Mask,limit> g{}, internal{};
    Mask white=0, jj=0, xx=0, ends=0;
    vector<Mask> pairs;
    vector<Core> cores;
    int n=0, goal;
    size_t pos=0;
    int parse(const string &s) {
        int i=n++;
        assert(i<limit && pos<s.size());
        char c=s[pos++];
        assert(c=='w'||c=='b'||c=='x'||c=='j');
        if(c=='w'||c=='x') white|=bit(i);
        if(c=='j') jj|=bit(i);
        if(c=='x') xx|=bit(i);
        while(pos<s.size() && s[pos]!=')') {
            int kind=s[pos++]-'0';
            assert(attach<=kind && kind<=bridge);
            int j=parse(s);
            assert(pos<s.size() && s[pos]==')');
            ++pos;
            g[i]|=bit(j); g[j]|=bit(i);
            if(kind==bridge) {
                assert(ends==0 && (bit(i)&jj) && (bit(j)&jj));
                ends=bit(i)|bit(j);
            }
            if(kind==pairEdge) pairs.push_back(bit(i)|bit(j));
            if(kind==subdivided) { internal[i]|=bit(j); internal[j]|=bit(i); }
        }
        return i;
    }
    Board(const string &s,int target):goal(target) {
        parse(s);
        assert(pos==s.size() && popcount(ends)==2);
        Mask rest=jj|xx;
        while(rest) {
            Mask part=low(rest);
            for(int i=0;i<n;i++) {
                Mask grow=part;
                for(Mask v=part;v;v-=low(v)) grow|=internal[at(v)];
                part=grow;
            }
            rest&=~part;
            Core c;
            Mask js=part&jj, xs=part&xx;
            assert(popcount(js)==1+popcount(xs));
            bool marked=js&ends;
            assert(popcount(js&ends)<=1 && (xs||marked));
            for(Mask v=js;v;v-=low(v)) {
                int j=at(v);
                for(Mask u=marked?0:v^low(v);u;u-=low(u)) {
                    assert(!(g[j]&low(u)));
                    c.chords.emplace_back(j,at(u));
                }
                // Expose j and match each X to its child J.
                Mask reached=bit(j);
                vector<Mask> masks;
                while(reached!=part) {
                    Mask before=reached;
                    for(Mask u=xs&~reached;u;u-=low(u)) {
                        Mask side=internal[at(u)];
                        if(!(side&reached)) continue;
                        assert(popcount(side)==2 && popcount(side&reached)==1);
                        masks.push_back(low(u)|(side&~reached));
                        reached|=low(u)|side;
                    }
                    assert(reached!=before);
                }
                c.matches.emplace_back(bit(j),masks);
            }
            assert(c.chords.empty()==marked);
            cores.push_back(std::move(c));
        }
    }
    bool success(Mask p,int score) const {
        int slack=popcount(p&white)-score;
        if(slack<0) return false;
        for(Mask a:pairs) if((a&p)==a) return false;
        for(auto &c:cores) {
            int delta=c.penalty(p);
            if(delta==2 || delta>slack) return false;
            slack-=delta;
        }
        return true;
    }
    mutable vector<Mask> path;
    bool walk(Mask p,int score,Count& visits) const {
        assert(p<seen.size());
        if(seen[p]==tag) return false;
        seen[p]=tag;
        add_count(visits);
        if(success(p,score)) {
            path={p};
            return true;
        }
        if(popcount(p)<=score) return false;
        for(int turn=0;turn<2;turn++) {
            for(Mask mids=p&(turn?white:~white);mids;mids-=low(mids)) {
                Mask mid=low(mids), a=g[at(mid)];
                for(Mask h=a&~p;h;h-=low(h))
                    for(Mask s=a&p;s;s-=low(s))
                        if(walk(p^low(h)^mid^low(s),score,visits)) {
                            path.push_back(p);
                            return true;
                        }
            }
        }
        return false;
    }
    bool solve(Count& visits) const {
        Mask full=bit(n)-1;
        auto start=[&](Mask p,int bonus) {
            if(!walk(p,goal-bonus,visits)) return false;
            cout<<"win "<<bonus;
            for(auto it=path.rbegin();it!=path.rend();++it) cout<<" "<<*it;
            cout<<"\n";
            return true;
        };
        fresh();
        for(Mask y=g[0];y;y-=low(y)) if(start(full^1^low(y),1)) return true;
        fresh();
        if(start(full^1,0)) return true;
        for(Mask y=g[0];y;y-=low(y)) if(start(full^low(y),0)) return true;
        return false;
    }
    Mask independent(Mask left,int need) const {
        if(!need || popcount(left)<need) return 0;
        Mask v=low(left);
        if(need==1) return v;
        Mask t=independent(left&~(v|g[at(v)]),need-1);
        return t?v|t:independent(left^v,need);
    }
    // The graph R has independence number |X|. For a larger independent
    // set of the current subgraph, try every possible missing edge in R.
    void extend(Count& visits) {
        if(solve(visits)) return;
        int k=popcount(xx)+1;
        Mask more=independent(jj,k);
        if(!more) more=independent(jj|xx,k);
        assert(more && popcount(more)==k && (more&jj));
        cout<<"split "<<more<<"\n";
        for(Mask v=more;v;v-=low(v))
            for(Mask w=v^low(v);w;w-=low(w)) {
                int i=at(v), j=at(w);
                assert(!(g[i]&bit(j)));
                if(!((bit(i)|bit(j))&jj)) continue;
                g[i]|=bit(j); g[j]|=bit(i);
                bool ok=solve(visits);
                assert(ok);
                g[i]^=bit(j); g[j]^=bit(i);
            }
    }
    void verify(Count& checks,Count& visits) {
        for(auto& core:cores) for(auto [x,y]:core.chords) {
            add_count(checks);
            g[x]|=bit(y); g[y]|=bit(x);
            extend(visits);
            g[x]^=bit(y); g[y]^=bit(x);
        }
    }
};

struct Stats { Count n=0, checks=0, visits=0; };
}
int main(int argc,char** argv) {
    if(argc!=2) return 2;
    string arg=argv[1];
    int n=arg=="23"?23:0;
    if(!n) return 2;
    const int trees=n-22, goal=5, last=10-trees;
    seen.resize(bit(n));
    Stats row[10];
    Count total=0;
    string field;
    while(cin>>field && field!="pair") {
        assert(field.size()==1 && field[0]>='3' && field[0]<='0'+last);
        int p=field[0]-'0';
        string expr;
        cin>>expr;
        assert(expr.size()==size_t(3*n-2));
        Board g(expr,goal);
        assert(g.n==n && int(g.cores.size())==trees+2 && int(g.pairs.size())==p);
        auto& s=row[p];
        add_count(s.n);
        add_count(total);
        if(total>100000) return 2;
        g.verify(s.checks,s.visits);
        if(total%500==0) cerr<<"completed "<<total<<endl;
    }
    assert(field=="pair");
    int size, count, required;
    Count products, history;
    cin>>size>>count>>required>>products>>history;
    assert(cin && size==n && count==trees && required==goal && products && history);
    cout<<n<<" "<<total<<endl;
    for(int p=3;p<=last;p++) {
        int k;
        Count roots, expressions, low_rows, unresolved, replays;
        cin>>k>>roots>>expressions>>low_rows>>unresolved>>replays;
        auto s=row[p];
        assert(cin && k==p && roots && roots<=expressions && low_rows<=roots);
        assert(unresolved<=expressions && replays<=unresolved && replays==s.n);
        assert(replays<=s.checks && s.checks<=s.visits);
        cout<<k<<" "<<s.n<<" "<<s.checks<<" "<<s.visits<<endl;
    }
    assert(!(cin>>field) && cin.eof());
    cout<<"verified"<<endl;
}
