// C++17. Read one tree, binary target and root degree per line.
// Forward search from internal one-hole positions, followed by jump replay.
#include <algorithm>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;

namespace {
constexpr int bit(int i) { return 1 << i; }
int sizeOf(int s) { return __builtin_popcount(unsigned(s)); }
int first(int s) { return __builtin_ctz(unsigned(s)); }
void require(bool q, const char* msg) { if (!q) throw logic_error(msg); }

using Edge = pair<int,int>;
struct Tree {
    int n = 0;
    vector<int> parent, depth, adj;
    explicit Tree(const string &code) {
        int p = -1;
        for (char c : code) {
            if (c=='(') {
                require(n < 19 && (n==0 || p>=0), "bad tree");
                parent.push_back(p);
                depth.push_back(p<0 ? 0 : depth[p]+1);
                adj.push_back(0);
                if (p>=0) link(p,n);
                p=n++;
            } else {
                require(c==')' && p>=0, "bad parentheses");
                p=parent[p];
            }
        }
        require(n>=15 && n<=19 && p==-1,"bad order");
    }
    void link(int a,int b) { adj[a] |= bit(b); adj[b] |= bit(a); }
    bool independent(int s) const {
        for (int t=s;t;t&=t-1) if (s&adj[first(t)]) return false;
        return true;
    }
    int input(const string &s) const {
        require(int(s.size())==n, "bad target length");
        int goal=0, leaves=bit(n)-1;
        for (int i=0;i<n;i++) {
            require(s[i]=='0' || s[i]=='1', "binary target");
            if (s[i]=='1') goal|=bit(i);
            if (i) leaves &= ~bit(parent[i]);
        }
        require((leaves&goal)==leaves && independent(goal), "bad original goal");
        return goal;
    }
};

// Use an integer priority only to find paths. Replay checks the exact
// quadratic irrational inequality, including equality.
constexpr int pairPrice=89, singlePrice=55;
int limit(int power, bool root) {
    int a=singlePrice,b=pairPrice;
    for (int j=0;j<power;j++) { int c=a+b; a=b; b=c; }
    return a+(root ? pairPrice : singlePrice);
}
bool nonpositive(int a,int b) {
    // a*phi+b <= 0 iff 2b+a + a*sqrt(5) <= 0.
    int c=2*b+a;
    if (!a) return c<=0;
    if (a>0) return c<0 && 5*a*a<=c*c;
    return c<=0 || c*c<=5*a*a;
}
bool exact(int pairs,int singles,int power,bool root) {
    int a=0,b=1;
    for(int i=0;i<power;i++) { int t=a; a+=b; b=t; }
    return nonpositive(pairs-a-int(root),singles-b-int(!root));
}

struct Jump { int a,b,c; };
struct Label {
    int previous;
    unsigned short price;
    unsigned char out,a,b,c;
};
enum Stage { done, start, seenF, seenS };
struct Forward {
    const Tree &g;
    int n,full;
    int maxPrice;
    vector<Label> lab;
    vector<int> touched;
    vector<vector<int>> buckets;
    explicit Forward(const Tree &tree)
        : g(tree), n(g.n), full(bit(n)-1),
          maxPrice(limit(n-11,true)), lab(4*bit(n)), buckets(maxPrice+1) {
        for (auto &l:lab) l.price=65535;
    }
    static int state(int s,Stage z) { return (s<<2)+z; }
    void relax(int s, Stage z, int cost, int out, int prev, int a, int b,int c) {
        if (cost>maxPrice || out>n) return;
        int id=state(s,z);
        auto &l=lab[id];
        if (cost>l.price || (cost==l.price && out>=l.out)) return;
        if (l.price==65535) touched.push_back(id);
        l.previous=prev; l.price=cost; l.out=out; l.a=a; l.b=b; l.c=c;
        buckets[cost].push_back(id);
    }

    // Stop at an independent subset of 'goal' missing at most one point.
    // With goal = -1, collect all terminal states within the budget.
    int run(int budget, int goal=-1) {
        for(int k:touched) lab[k].price=65535;
        touched.clear();
        require(budget>=0 && budget<int(buckets.size()),"bad budget");
        for(auto &q:buckets) q.clear();
        maxPrice=budget;
        for(int hole=0;hole<n;hole++)
            relax(full^bit(hole),start,0,0,-1,0,0,0);
        for(int cost=0;cost<=budget;cost++) {
            auto &q=buckets[cost];
            for(size_t ix=0;ix<q.size();ix++) {
                int id=q[ix];
                if(lab[id].price!=cost) continue;
                int s=id>>2, out=lab[id].out;
                Stage z=Stage(id&3);
                if(goal>=0 && z==done && !(s&~goal) && sizeOf(s^goal)<=1) return s;
                if(!(s&1)) {
                    relax(s|1,z==start?seenF:done,cost+pairPrice,out,id,n+1,n,0);
                } else {
                    if(z==done || z==seenF)
                        relax(s^1,done,cost+pairPrice,out+1,id,0,n,n+1);
                    for(int h=g.adj[0];h;h&=h-1) {
                        int v=first(h), next=s^1^bit(v);
                        if(s&bit(v)) {
                            if(z==done) relax(next,done,cost+singlePrice,out+1,id,v,0,n);
                        } else if(z!=seenS) {
                            relax(next,z==start?seenS:done,cost+singlePrice,out,id,n,0,v);
                        }
                    }
                }
                for(int mid=s;mid;mid&=mid-1) {
                    int b=first(mid),occupied=g.adj[b]&s, vacant=g.adj[b]&~s;
                    if(!occupied || !vacant) continue;
                    int v=s^bit(b);
                    for(int x=occupied;x;x&=x-1) for(int y=vacant;y;y&=y-1) {
                        relax(v^(x&-x)^(y&-y),z,cost,out,id,first(x),b,first(y));
                    }
                }
            }
        }
        return -1;
    }
};

struct Stats {
    int cases=0,one=0,two=0,shorter=0,chords=0,searches=0,traces=0,steps=0;
    int equals=0,rootLost=0,worstOut=0;
} stats;
bool writeTrace=false;

void verify(const Forward &search, int goal, int result, int power) {
    const auto &g=search.g;
    int n=g.n,full=bit(n)-1,id=search.state(result,done);
    vector<Jump> moves;
    while(search.lab[id].previous!=-1) {
        const Label &l=search.lab[id];
        moves.push_back({l.a,l.b,l.c});
        id=l.previous;
        require(moves.size()<search.lab.size(),"cycle");
    }
    reverse(moves.begin(),moves.end());
    int s=id>>2;
    require(sizeOf(full^s)==1,"first hole");
    if(writeTrace) cout<<" witness "<<power<<" "<<result<<" "<<first(full^s);
    auto adj=[&](int a,int b) {
        if(a>b) swap(a,b);
        if(b==n+1) return a==n;
        if(b==n) return a==0;
        return (g.adj[a]&bit(b))!=0;
    };
    string word;
    int p=0,b=0,out=0;
    for(auto j:moves) {
        if(writeTrace) cout<<" "<<j.a<<","<<j.b<<","<<j.c;
        require(j.a!=j.c && adj(j.a,j.b) && adj(j.b,j.c),"invalid path");
        int taken=bit(j.a)|bit(j.b);
        int before=s|(taken&~full);
        require((before&taken)==taken && !(before&bit(j.c)), "illegal jump");
        s=((before^taken)|bit(j.c))&full;
        if(j.a>=n || j.c>=n) {
            char letter=j.a==n+1?'F':j.c==n+1?'E':j.a==n?'S':'R';
            word+=letter;
            if(letter=='E' || letter=='F') p++; else b++;
            if(j.c>=n) out++;
        }
    }
    if(writeTrace) cout<<"\n";
    auto head=word.substr(0,2);
    require(head=="FS" || head=="SF" || head=="FF" || head=="FE","initial letters");
    require(out<=n && s==result && g.independent(s), "bad terminal state");
    require(exact(p,b,power,goal&1) && exact(p,b,power,s&1),"overweight");
    require(search.lab[search.state(result,done)].price==p*pairPrice+b*singlePrice,
            "price mismatch");
    int A=0,B=1;
    for(int i=0;i<power;i++) { int t=A; A+=B; B=t; }
    stats.equals+=(p==A+(goal&1) && b==B+1-(goal&1));
    stats.rootLost+=((goal&1) && !(s&1));
    stats.worstOut=max(stats.worstOut,out);
    ++stats.traces;
    stats.steps+=int(moves.size());
}

// Enumerate every missing edge that could invalidate the exchanged set
// or the auxiliary replacement of q by x on the unmodified tree.
bool eligible(const Tree &g,int target,int j,int mindepth,set<Edge> &blocked) {
    int added=j&~target;
    if(!added || sizeOf(added)>2 || (added&1) || sizeOf(j)<sizeOf(target)-1 ||
       !g.independent(j)) return false;
    auto avoid=[&](int x,int others) {
        for(int u=others;u;u&=u-1) blocked.emplace(min(x,first(u)),max(x,first(u)));
    };
    for(int t=added;t;t&=t-1) {
        int y=first(t), x=g.parent[y];
        if(g.depth[y]<mindepth) return false;
        avoid(y,j^bit(y));
        int children=sizeOf(g.adj[x])-(x>0);
        if(!(target&bit(x)) && children<2) {
            if(g.depth[x]<mindepth) return false;
            int q=g.parent[x];
            if(q<=0 || !(target&bit(q))) return false;
            require(g.independent((target^bit(q))|bit(x)), "auxiliary exchange");
            avoid(x,target^bit(q));
        }
    }
    return true;
}

bool exchange(const Tree &g, const Forward &base, int target, int mindepth,
              Tree &augmented, Forward &chord) {
    vector<tuple<int,int,int,int>> candidates;
    int n=g.n;
    for(int id:base.touched) if((id&3)==done) {
        int j=id>>2;
        if(base.lab[id].price>limit(n-12,target&1)) continue;
        set<Edge> blocked;
        if(eligible(g,target,j,mindepth,blocked)) {
            candidates.emplace_back(sizeOf(j&~target),int(blocked.size()),
                                    base.lab[id].price,j);
        }
    }
    sort(candidates.begin(),candidates.end());
    set<Edge> pass,fail;
    for(auto [number,count,price,j]:candidates) {
        set<Edge> blocked;
        require(eligible(g,target,j,mindepth,blocked),"candidate");
        require(count==int(blocked.size()) && price==base.lab[4*j].price,"index mismatch");
        bool ok=true;
        if(writeTrace) cout<<"try "<<mindepth<<" "<<j<<"\n";
        for(auto edge:blocked) {
            auto [a,b]=edge;
            require(a<b && !(g.adj[a]&bit(b)) && !((target&bit(a)) && (target&bit(b))),
                    "illegal blocking edge");
            if(fail.count(edge)) { ok=false; break; }
            if(pass.count(edge)) continue;
            augmented=g;
            augmented.link(a,b);
            stats.searches++;
            int s=chord.run(limit(n-12,target&1),target);
            if(s<0) { fail.insert(edge); ok=false; break; }
            if(writeTrace) cout<<"edge "<<a<<" "<<b;
            require(!(s&~target) && sizeOf(s^target)<=1,"bad subset");
            verify(chord,target,s,n-12);
            pass.insert(edge);
        }
        if(ok) {
            if(writeTrace) cout<<"exchange "<<j;
            verify(base,target,j,n-12);
            ++stats.cases;
            if(mindepth<5) ++stats.shorter;
            else if(number==1) ++stats.one;
            else ++stats.two;
            stats.chords+=count;
            return true;
        }
    }
    return false;
}
} // namespace

int main(int argc,char **argv) {
    require(argc==1 || (argc==2 && string(argv[1])=="--trace"),"options");
    writeTrace=argc==2 && string(argv[1])=="--trace";
    string tree,goal;
    int degree;
    map<string,set<string>> groups;
    while(cin>>tree>>goal>>degree) {
        Tree g(tree);
        require(sizeOf(g.adj[0])==degree,"root degree");
        require(groups[tree].insert(goal).second,"duplicate");
    }
    require(cin.eof(),"bad input");
    for(const auto &[t,goals]:groups) {
        Tree g(t),h(t);
        Forward base(g), chord(h);
        int n=g.n;
        int budget=limit(n-12,true);
        base.run(budget);
        for(const auto &i:goals) {
            int s=g.input(i);
            if(writeTrace) cout<<"case "<<t<<" "<<i<<"\n";
            if(!exchange(g,base,s,5,h,chord)) {
                require(n==15,"unexpected relaxation");
                h=g;
                int x=chord.run(limit(n-11,s&1),s);
                if(x>=0) {
                    require(!(x&~s) && sizeOf(s^x)<=1,"short target");
                    if(writeTrace) cout<<"short";
                    verify(chord,s,x,n-11);
                }
                require(x>=0 && exchange(g,base,s,3,h,chord),"missing exchange");
            }
        }
    }
    require(groups.size()==258 && stats.cases==939 && stats.one==934 &&
            stats.two==2 && stats.shorter==3, "coverage");
    cout<<"trees "<<groups.size()<<" cases "<<stats.cases<<" one "<<stats.one
        <<" two "<<stats.two<<" short "<<stats.shorter<<" chords "<<stats.chords
        <<" searches "<<stats.searches<<" witnesses "<<stats.traces
        <<" jumps "<<stats.steps<<" equality "<<stats.equals
        <<" root-omissions "<<stats.rootLost<<" max-out "<<stats.worstOut<<"\n";
}
