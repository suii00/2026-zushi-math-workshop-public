// Replay the small list left by check_forest.cpp. Only its stdout is input.
// The move search and endpoint test extend the 20-vertex replay in LowMatching.md.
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
constexpr int limit=25;
constexpr Mask bit(int i) { assert(0<=i && i<=limit); return Mask(1)<<i; }
int at(Mask v) { assert(v); return countr_zero(v); }
Mask low(Mask v) { return v&-v; }
struct Core {
    vector<pair<int,int>> chords;
    vector<pair<Mask,vector<Mask>>> matches;
    bool valid(Mask p) const {
        for(auto &[exposed,pairs]:matches) if(!(exposed&p)) {
            if(none_of(pairs.begin(),pairs.end(),[&](Mask s){return (p&s)==s;}))
                return true;
        }
        return false;
    }
};
enum Rule { attach, pairEdge, subdivided, closeTree };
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
    Mask white=0, jj=0, xx=0;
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
            assert(attach<=kind && kind<=closeTree);
            int j=parse(s);
            assert(pos<s.size() && s[pos]==')');
            ++pos;
            g[i]|=bit(j); g[j]|=bit(i);
            if(kind==pairEdge) pairs.push_back(bit(i)|bit(j));
            if(kind==subdivided) { internal[i]|=bit(j); internal[j]|=bit(i); }
        }
        return i;
    }
    Board(const string &s,int target):goal(target) {
        parse(s);
        assert(pos==s.size());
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
            assert(xs && popcount(js)==1+popcount(xs));
            for(Mask v=js;v;v-=low(v)) {
                int j=at(v);
                for(Mask u=v^low(v);u;u-=low(u)) {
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
            assert(!c.chords.empty());
            cores.push_back(std::move(c));
        }
    }
    bool success(Mask p,int score) const {
        if(popcount(p&white)<score) return false;
        for(Mask a:pairs) if((a&p)==a) return false;
        for(auto &c:cores) if(!c.valid(p)) return false;
        return true;
    }
#ifdef VERIFY_MOVES
    mutable vector<Mask> path;
    // Independently choose a partner for each white subdivision vertex.
    bool match(Mask p,Mask remaining,Mask free) const {
        if(!remaining) return !(p&free);
        Mask x=low(remaining);
        for(Mask v=internal[at(x)]&free;v;v-=low(v)) {
            auto j=low(v);
            if((p&x) && (p&j)) continue;
            if(match(p,remaining^x,free^j)) return true;
        }
        return false;
    }
    void replay(Mask start,int bonus) const {
        assert(!path.empty() && path.back()==start);
        Mask missing=(bit(n)-1)^start;
        if(bonus==1) {
            assert((missing&1) && popcount(missing)==2 && (missing&g[0]));
        } else {
            assert(!bonus && popcount(missing)==1 && (missing&(g[0]|1)));
        }
        for(size_t i=path.size()-1;i>0;i--) {
            Mask p=path[i], q=path[i-1], from=p&~q, to=q&~p;
            assert(popcount(from)==2 && popcount(to)==1);
            int x=at(from), y=at(from^low(from));
            assert((g[x]&bit(y)) && ((g[x]|g[y])&to));
        }
        Mask p=path.front();
        assert(popcount(p&white)+bonus>=goal);
        for(Mask pair:pairs) assert(pair&~p);
        assert(match(p,xx,jj));
    }
#endif
    bool walk(Mask p,int score,Count& visits) const {
        assert(p<seen.size());
        if(seen[p]==tag) return false;
        seen[p]=tag;
        add_count(visits);
        if(success(p,score)) {
#ifdef VERIFY_MOVES
            path={p};
#endif
            return true;
        }
        if(popcount(p)<=score) return false;
        for(int turn=0;turn<2;turn++) {
            for(Mask mids=p&(turn?white:~white);mids;mids-=low(mids)) {
                Mask mid=low(mids), a=g[at(mid)];
                for(Mask h=a&~p;h;h-=low(h))
                    for(Mask s=a&p;s;s-=low(s))
                        if(walk(p^low(h)^mid^low(s),score,visits)) {
#ifdef VERIFY_MOVES
                            path.push_back(p);
#endif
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
#ifdef VERIFY_MOVES
            replay(p,bonus);
#endif
            return true;
        };
        fresh();
        for(Mask y=g[0];y;y-=low(y)) if(start(full^1^low(y),1)) return true;
        fresh();
        if(start(full^1,0)) return true;
        for(Mask y=g[0];y;y-=low(y)) if(start(full^low(y),0)) return true;
        return false;
    }
    void verify(size_t i, Count& checks, Count& visits) {
        if(i==cores.size()) {
            add_count(checks);
            bool ok=solve(visits);
            if(!ok) {
                for(int j=0;j<n;j++) cerr<<g[j]<<" ";
                cerr<<endl;
            }
            assert(ok);
            return;
        }
        for(auto [x,y]:cores[i].chords) {
            g[x]|=bit(y); g[y]|=bit(x);
            verify(i+1,checks,visits);
            g[x]^=bit(y); g[y]^=bit(x);
        }
    }
};

struct Stats { Count n=0, checks=0, visits=0; };
}
int main(int argc,char** argv) {
    if(argc!=2) return 2;
    string arg=argv[1];
    int n=arg=="20"?20:arg=="24"?24:arg=="25"?25:0;
    if(!n) return 2;
    const int trees=n==25?3:2, goal=n==20?5:6, last=(n-trees)/2-trees;
    seen.resize(bit(n));
    Stats row[10];
    Count total=0;
    string field;
    while(cin>>field && field!="forest") {
        assert(field.size()==1 && field[0]>='2' && field[0]<='0'+last);
        int p=field[0]-'0';
        string expr;
        cin>>expr;
        assert(expr.size()==size_t(3*n-2));
        Board g(expr,goal);
        assert(g.n==n && int(g.cores.size())==trees && int(g.pairs.size())==p);
        auto& s=row[p];
        add_count(s.n);
        add_count(total);
        if(total>100000) return 2;
        g.verify(0,s.checks,s.visits);
        if(total%500==0) cerr<<"completed "<<total<<endl;
    }
    assert(field=="forest");
    int size, count, required;
    Count products, history;
    cin>>size>>count>>required>>products>>history;
    assert(cin && size==n && count==trees && required==goal && products && history);
    cout<<n<<" "<<total<<endl;
    for(int p=2;p<=last;p++) {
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
