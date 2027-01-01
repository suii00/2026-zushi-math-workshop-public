// LowMatching.md. Occupation sets are bit masks, counts are unsigned 64-bit.
// The twenty words and their synchronization follow
// research-round-34/root/check_nine_cover.cpp.
#include <bit>
#include <cstdint>
#include <functional>
#include <limits>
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
const array<string,20> words = {
    "", "D", "U", "DC", "DD", "DL", "DU", "UC",
    "UD", "UL", "DLC", "UCC", "UCD", "UCL", "UCU", "UCUC", "DUC","DDD","DLL","DLD"
};
constexpr int W=20;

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
        left[i] = expand(words[i],10);
        right[i] = expand(words[i],6);
    }
    set<Triple> rules;
    for (int i = 0; i < W; ++i) for (int j = 0; j < W; ++j)
        for (auto &a : left[i]) for (auto &b : right[j])
            join(a,b,"",i,j,rules);

    single_rules.assign(rules.begin(),rules.end());
    assert(single_rules.size() == 370);
    assert(words[1]=="D" && words[2]=="U" && words[3]=="DC" && words[7]=="UC");
#ifdef REVERSE_RULES
    reverse(single_rules.begin(),single_rules.end());
#endif
}

using Count = uint64_t;
void add_count(Count& a, Count b=1) {
    assert(a<=numeric_limits<Count>::max()-b);
    a+=b;
}

// r < t. White-black pairs and the remaining components, as in NineCover.md.
namespace rest {
enum Type { B, WP, S, T, L, H, kinds };
constexpr int maxP=6, maxR=13;
struct Test { int p, r, goal; };
const Test cases[] = {
    {3,8,3}, {4,6,3},                         // (nu,tau,r) = (7,8,0)
    {3,12,4}, {4,10,4}, {5,8,4}, {6,6,4},   // (9,10,0), including (9,11,0)
    {3,13,4}, {4,11,4},                       // (9,11,1)
    {4,13,4}                                  // (10,12,1)
};
struct Score {
    // For >=i white pegs (cap 4), a lower bound on remaining pegs (cap 6).
    array<int8_t,5> a{-1,-1,-1,-1,-1};
    void update(int w, int h) {
        for(int i=0;i<=min(4,w);++i) a[i]=max<int>(a[i],min(6,h));
    }
    void combine(const Score& x,const Score& y) {
        for(int i=0;i<=4 && x.a[i]>=0;++i) for(int j=0;j<=4 && y.a[j]>=0;++j)
            update(i+j,x.a[i]+y.a[j]);
    }
    int best() const {
        int b=-1;
        for(int i=0;i<=4 && a[i]>=0;++i) b=max(b,i+(a[i]>=1)+(a[i]>=6));
        return b;
    }
};
struct Row {
    Score entry[2][W]; // 1 requires a hole in the open piece.
    bool le(const Row& b) const {
        for(int i=0;i<2;++i) for(int j=0;j<W;++j) for(int k=0;k<=4;++k)
            if(entry[i][j].a[k]>b.entry[i][j].a[k]) return false;
        return true;
    }
};
vector<Row> bucket[kinds][maxP+1][maxR+1];
Count total=0, roots[maxP+1][maxR+1][3]={};
int least[maxP+1][maxR+1]={};

void put(Type c,int p,int r,const Row &z) {
    assert(0<=c && c<kinds && 0<=p && p<=maxP && 0<=r && r<=maxR);
    add_count(total);
    if(c==S || c==T || c==H) for(auto test:cases) if(p==test.p && r==test.r) {
        auto &w=z.entry[c==H];
        int gain=max({w[1].best(),w[2].best()+1,w[7].best()});
        assert(gain>=test.goal);
        int &m=least[p][r];
        m=m ? min(m,gain) : gain;
        add_count(roots[p][r][c==S ? 0 : c==T ? 1 : 2]);
    }
    auto &v=bucket[c][p][r];
    for(auto &a:v) if(a.le(z)) return;
    erase_if(v,[&](const Row& a){return z.le(a);});
    v.push_back(z);
}
void run() {
    for(Type c:{B,WP,L}) {
        Row a;
        a.entry[0][0].update(c==WP,c==L);
        a.entry[0][3]=a.entry[0][0];
        a.entry[0][1].update(0,0);
        a.entry[1][1].update(0,0);
        put(c,0,c==L,a);
    }
    enum Bond { closePair, extendRest, attach };
    auto pending=[](Type c){return c==B || c==WP;};
    for(int n=2;n<=21;++n) for(Type c:{B,WP,S,T,L,H}) for(int p=0;p<=maxP;++p) {
        int r=n-2*p-pending(c);
        if(r<0 || r>maxR) continue;
        if(none_of(begin(cases),end(cases),[&](Test t){return p+pending(c)<=t.p && r<=t.r;}))
            continue;
        auto join_all=[&](Type left, Type right, Bond kind) {
            int u=p-(kind==closePair);
            for(int i=0;i<=u;++i) for(int j=0;j<=r;++j) {
                if(kind==closePair && (i||j)) continue;
                auto &l=bucket[left][i][j], &rr=bucket[right][u-i][r-j];
                if(l.empty() || rr.empty()) continue;
                int size=2*i+j+pending(left);
                assert(size>0 && size<n && size+2*(u-i)+r-j+pending(right)==n);
                for(auto &a:l) for(auto &b:rr) {
                    Row z;
                    for(auto [d,x,y]:single_rules) {
                        auto add=[&](int k,int h,int v) {
                            z.entry[k][d].combine(a.entry[h][x],b.entry[v][y]);
                        };
                        if(kind==closePair) {
                            add(0,0,1); add(0,1,0);
                        } else if(kind==extendRest) {
                            add(0,0,0); add(1,0,1); add(1,1,0);
                        } else for(int h=0;h<2;++h) add(h,h,right==H);
                    }
                    put(c,p,r,z);
                }
            }
        };
        if(c==S) join_all(B,WP,closePair);
        if(c==T) join_all(WP,B,closePair);
        if(c==H) for(Type a:{L,H}) for(Type b:{L,H}) join_all(a,b,extendRest);
        join_all(c,S,attach);
        if(c==B||c==S) for(Type q:{T,H}) join_all(c,q,attach);
    }
    cout<<"rest "<<total<<"\n";
    for(auto [p,r,goal]:cases) {
        cout<<p<<" "<<r<<" "<<goal<<" "<<least[p][r];
        for(auto v:roots[p][r]) { assert(v>0); cout<<" "<<v; }
        cout<<"\n";
    }
}
} // rest

// r = t. A small number of expressions need a search with the J-J edges.
namespace forest {
using Mask=uint32_t;
constexpr int limit=22;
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
vector<unsigned> seen(bit(limit));
unsigned tag=0;
void fresh() {
    assert(tag<numeric_limits<unsigned>::max());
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
    bool walk(Mask p,int score,Count& visits) const {
        if(seen[p]==tag) return false;
        seen[p]=tag;
        add_count(visits);
        if(success(p,score)) return true;
        if(popcount(p)<=score) return false;
        for(int turn=0;turn<2;turn++) {
            for(Mask mids=p&(turn?white:~white);mids;mids-=low(mids)) {
                Mask mid=low(mids), a=g[at(mid)];
                for(Mask h=a&~p;h;h-=low(h))
                    for(Mask s=a&p;s;s-=low(s))
                        if(walk(p^low(h)^mid^low(s),score,visits)) return true;
            }
        }
        return false;
    }
    bool solve(Count& visits) const {
        Mask full=bit(n)-1;
        fresh();
        for(Mask y=g[0];y;y-=low(y)) if(walk(full^1^low(y),goal-1,visits)) return true;
        fresh();
        if(walk(full^1,goal,visits)) return true;
        for(Mask y=g[0];y;y-=low(y)) if(walk(full^low(y),goal,visits)) return true;
        return false;
    }
    void verify(size_t i, Count& checks, Count& visits) {
        if(i==cores.size()) {
            add_count(checks);
            bool ok=solve(visits);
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

enum Kind { B, WP, S, T, J, X, Y, Z, H, countKinds };
enum Mode { pending, emptyRoot, complete, fullJ, modes };
constexpr int imp=-50;
struct Value {
    int8_t a[modes][W];
    string name;
    Value() { for(auto &v:a) for(auto &e:v) e=imp; }
    bool le(const Value &b) const {
        for(int i=0;i<modes;i++) for(int j=0;j<W;j++) if(a[i][j]>b.a[i][j]) return false;
        return true;
    }
    int gain() const {
        int g=imp;
        for(int w:{1,2,7}) for(int i:{complete,fullJ}) if(a[i][w]!=imp)
            g=max(g,a[i][w]+(w==2)+(i==fullJ));
        return g;
    }
};
Value combine(const Value &a,const Value &b,Rule rule) {
    Value c;
    for(auto [q,x,y]:single_rules) {
        auto add=[&](int k,int i,int j,int bonus=0) {
            int s=a.a[i][x],t=b.a[j][y];
            if(s==imp || t==imp) return;
            assert(0<=s+t+bonus && s+t+bonus<=limit);
            c.a[k][q]=max<int>(c.a[k][q],s+t+bonus);
        };
        if(rule==pairEdge || rule==subdivided) {
            add(complete,emptyRoot,pending);
            add(complete,pending,emptyRoot);
            if(rule==subdivided) {
                for(int i=0;i<=complete;i++) add(i,i,complete);
                add(fullJ,fullJ,fullJ);
            }
        } else for(int i=0;i<modes;i++) {
            add(i,i,complete);
            if(rule==closeTree) add(i,i,fullJ,1);
        }
    }
    c.name=a.name+"0123"[rule]+b.name+")";
    return c;
}

// An origin refers only to rows at strictly smaller sizes. Their buckets
// have been finalized and will not move during subsequent insertions.
struct Row;
struct Origin { const Row *a,*b; Rule kind; };
struct Row : Value {
    vector<Origin> origins;
    Count weight=1;
    void absorb(const Row& z) {
        add_count(weight,z.weight);
        origins.insert(origins.end(),z.origins.begin(),z.origins.end());
    }
};
using Test=function<bool(const Value &)>;
using Visit=function<void(const Value &)>;
struct Statistics {
    Count roots=0, expressions=0, low=0, replays=0, checks=0, visits=0;
};
constexpr int maxP=8, maxC=2;
struct Check {
    int n, trees, first, last, goal;
    vector<Row> bucket[countKinds][limit+1][maxP+1][maxC+1];
    Statistics stats[maxP+1]{};
    Count total=0,history=0;

    Check(int size,int components,int lo,int hi,int target):
        n(size),trees(components),first(lo),last(hi),goal(target) {}

    // If the weaker bound fails, open the stored productions, one input
    // at a time. Each test is monotone with respect to the table entries.
    void refine(const Row &base,const Test &ok,const Visit &visit) {
        if(base.origins.empty()) { assert(base.name.size()==1); visit(base); return; }
        for(auto [a,b,k]:base.origins) {
            add_count(history);
            if(ok(combine(*a,*b,k))) continue;
            refine(*a,[&](auto &x){return ok(combine(x,*b,k));},[&](auto &x) {
                if(ok(combine(x,*b,k))) return;
                refine(*b,[&](auto &y){return ok(combine(x,y,k));},[&](auto &y) {
                    Value z=combine(x,y,k);
                    if(!ok(z)) visit(z);
                });
            });
        }
    }
    void put(Kind k,int size,int p,int r,Row z) {
        assert(0<=p && p<=last && 0<size && size<=n && r>=0 && r<=trees);
        if(k>=J && r==trees) return;
        add_count(total);
        if(size==n && p>=first && ((r==trees && (k==S||k==T)) ||
            (r==trees-1 && (k==H||k==Z)))) {
            auto &s=stats[p];
            add_count(s.roots);
            add_count(s.expressions,z.weight);
            if(z.gain()<goal) {
                add_count(s.low);
                refine(z,[&](auto &v){return v.gain()>=goal;},[&](auto &v) {
                    add_count(s.replays);
                    Board g(v.name,goal);
                    assert(g.n==n && int(g.cores.size())==trees && int(g.pairs.size())==p);
                    g.verify(0,s.checks,s.visits);
                });
            }
        }
        if(size==n) return;
        auto &v=bucket[k][size][p][r];
        for(auto &a:v) if(a.le(z)) { a.absorb(z); return; }
        erase_if(v,[&](const Row &a) {
            if(!z.le(a)) return false;
            z.absorb(a);
            return true;
        });
        v.push_back(std::move(z));
    }

    void run() {
        for(Kind k:{B,WP,J,X}) {
            Row a;
            a.a[pending][0]=a.a[pending][3]=(k==WP||k==X);
            a.a[pending][1]=a.a[emptyRoot][1]=0;
            if(k==J) a.a[complete][1]=a.a[fullJ][0]=a.a[fullJ][3]=0;
            if(k==X) a.a[fullJ][1]=0;
            a.name=string(1,"bwstjxYZh"[k]);
            put(k,1,0,0,std::move(a));
        }
        for(int size=2;size<=n;size++) {
            auto join_all=[&](Kind out,Kind left,Kind right,Rule rule) {
                for(int l=1;l<size;l++) {
                    if(rule==pairEdge && l!=1) continue;
                    for(int i=0;i<=last;i++) for(int a=0;a<=trees;a++) {
                        auto &u=bucket[left][l][i][a];
                        if(u.empty()) continue;
                        for(int j=0;j<=last-i-(rule==pairEdge);j++)
                            for(int b=0;b<=trees-a-(rule==closeTree);b++) {
                                auto &v=bucket[right][size-l][j][b];
                                for(auto &x:u) for(auto &y:v) {
                                    Row z;
                                    static_cast<Value&>(z)=combine(x,y,rule);
                                    assert(y.weight && x.weight<=numeric_limits<Count>::max()/y.weight);
                                    z.weight=x.weight*y.weight;
                                    z.origins.push_back({&x,&y,rule});
                                    put(out,size,i+j+(rule==pairEdge),a+b+(rule==closeTree),std::move(z));
                                }
                            }
                    }
                }
            };
            join_all(S,B,WP,pairEdge);
            join_all(T,WP,B,pairEdge);
            for(Kind a:{J,H}) {
                join_all(Y,X,a,subdivided);
                join_all(Z,Y,a,subdivided);
                join_all(H,a,Y,subdivided);
            }
            for(Kind k:{B,WP,S,T,J,H,X}) {
                join_all(k,k,S,attach);
                if(k==B||k==S) join_all(k,k,T,attach);
                if(k==B||k==S||k>=J) for(Kind f:{H,Z})
                    if(k!=X || f!=Z) join_all(k,k,f,closeTree);
            }
        }
        cout<<"forest "<<n<<" "<<trees<<" "<<goal<<" "<<total<<" "<<history<<"\n";
        for(int i=first;i<=last;i++) {
            auto s=stats[i];
            assert(s.roots>0 && s.expressions>=s.roots && s.checks>=s.replays);
            cout<<i<<" "<<s.roots<<" "<<s.expressions<<" "<<s.low<<" "<<s.replays
                <<" "<<s.checks<<" "<<s.visits<<"\n";
        }
    }
};
void run() {
    Check(15,1,2,6,4).run();
    Check(19,1,2,8,5).run();
    Check(20,2,2,7,5).run();
    Check(22,2,3,8,5).run();
}
} // forest
} // namespace

int main() {
    build_rules();
    rest::run();
    forest::run();
    cout<<"verified\n";
}
