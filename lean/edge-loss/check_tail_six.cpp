// C++17. Independent forward check of the six residual cases of Rigidity2.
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
    explicit Tree(int size):n(size),parent(size,-1),depth(size,0),adj(size,0) {}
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
int limit(int power, bool root, bool weak=false) {
    int a=singlePrice,b=pairPrice;
    for (int j=0;j<power;j++) { int c=a+b; a=b; b=c; }
    return (weak ? a : 23*a/25)+(root ? pairPrice : singlePrice);
}
bool nonpositive(int a,int b) {
    // a*phi+b <= 0 iff 2b+a + a*sqrt(5) <= 0.
    int c=2*b+a;
    if (!a) return c<=0;
    if (a>0) return c<0 && 5*a*a<=c*c;
    return c<=0 || c*c<=5*a*a;
}
bool exact(int pairs,int singles,int power,bool root,bool weak) {
    int a=0,b=1;
    for(int i=0;i<power;i++) { int t=a; a+=b; b=t; }
    if (power==-1) return nonpositive(pairs,singles-17);
    int r = weak ? 40 : 37;
    return nonpositive(40*(pairs-int(root))-r*a,40*(singles-int(!root))-r*b);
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
          maxPrice(35*singlePrice), lab(4*bit(n)), buckets(maxPrice+1) {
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
    int one=0,two=0,chords=0,searches=0,traces=0,steps=0;
    int worstOut=0;
} stats;

void verify(const Forward &search, int goal, int result, int power, bool weak=false) {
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
    auto adj=[&](int a,int b) {
        if(a>b) swap(a,b);
        if(b==n+1) return a==n;
        if(b==n) return a==0;
        return (g.adj[a]&bit(b))!=0;
    };
    string word;
    int p=0,b=0,out=0;
    for(auto j:moves) {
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
    auto head=word.substr(0,2);
    require(head=="FS" || head=="SF" || head=="FF" || head=="FE","initial letters");
    require(out<=n && s==result && g.independent(s), "bad terminal state");
    require(exact(p,b,power,goal&1,weak),"overweight");
    require(search.lab[search.state(result,done)].price==p*pairPrice+b*singlePrice,
            "price mismatch");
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
            if(q<0 || !(target&bit(q))) return false;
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
            require(!(s&~target) && sizeOf(s^target)<=1,"bad subset");
            verify(chord,target,s,n-12);
            pass.insert(edge);
        }
        if(ok) {
            verify(base,target,j,n-12);
            if(number==1) ++stats.one;
            else ++stats.two;
            stats.chords+=count;
            return true;
        }
    }
    return false;
}
struct Tail { vector<int> parents; string target; };
const Tail tails[]={
    {{0,1,2,2,4,5,6,7,8,9,10,8,12,13},"010110010101101"},
    {{0,1,2,3,3,5,6,7,8,9,10,11,10,13},"101011001010101"},
    {{0,1,2,3,4,5,3,7,8,9,10,8,12,13},"101010110101101"},
    {{0,1,2,3,4,5,6,7,8,4,10,11,12,13},"010101010110101"},
    {{0,1,2,3,4,5,6,7,8,9,10,11,10,13},"010100101010101"},
    {{0,1,2,3,4,5,6,7,8,9,10,11,12,13},"101010010100101"}
};

int rotations=0, near[5]{}, missed[5]{}, inner=0, keepers=0;
void external(int i,const Tree& t,int target) {
    for(int y=1;y<15;y++) {
        // Rebuild each rerooted tree with a fresh labelling.
        Tree remote(15);
        auto label=[&](int v) { return (v+15-y)%15; };
        int goal=0;
        for(int v=0;v<15;v++) {
            if(v!=0) remote.link(label(v),label(t.parent[v]));
            if(target&bit(v)) goal|=bit(label(v));
        }
        Forward search(remote);
        int result=search.run(17*singlePrice,goal);
        require(result>=0,"rerooting failure");
        verify(search,goal,result,-1);
        ++rotations;
        for(int h=1;h<=4;h++) {
            Tree g(15+h);
            for(int v=1;v<15;v++) g.link(v+h,t.parent[v]+h);
            for(int v=0;v<h;v++) g.link(v,v+1);
            g.link(0,h+y);
            Forward run(g);
            run.run(limit(3+h,true));
            for(int v=0;v<bit(h);v++) {
                int s=(target<<h)|v;
                if(!g.independent(s)) continue;
                ++near[h];
                bool found=false;
                auto test=[&](int result) {
                    if(found || run.lab[4*result].price>limit(3+h,s&1)) return;
                    verify(run,s,result,3+h);
                    found=true;
                };
                test(s);
                for(int j=s;j;j&=j-1) test(s^(j&-j));
                if(!found) {
                    ++missed[h];
                    require(i==5 && (!(v&1) || (target&bit(t.parent[y]))),
                            "unresolved external chord");
                }
            }
        }
    }
}

// A reached independent target rules out every supergraph except those
// containing a pair that breaks its independence. Recurse on just those
// pairs, in any order, memoizing by adjacency rather than by a last edge.
void internal(int i,const Tree& base,const Tree& g,int target,
              set<vector<int>>& visited) {
    if(!visited.insert(g.adj).second) return;
    ++inner;
    vector<Edge> clauses;
    {
        Forward search(g);
        int cap=limit(3,target&1);
        search.run(cap);
        int goal=-1,least=1000;
        for(int key:search.touched) {
            if(key%4) continue;
            int s=key/4;
            if((s&1)>(target&1) || sizeOf(s)<sizeOf(target)-1 || !g.independent(s)) continue;
            int total=sizeOf(s),old=sizeOf(s&target);
            int possible=(total*(total-1)-old*(old-1))/2;
            if(possible<least) { least=possible; goal=s; }
        }
        if(goal>=0) {
            verify(search,target,goal,3);
            if(!least) return;
        } else {
            Tree wanted=base;
            if(i==3) {
                wanted.link(6,9);
                wanted.link(11,14);
            }
            require((i==2 || i==3) && g.adj==wanted.adj,"unexpected survivor");
            int r=search.run(limit(3,target&1,true),target);
            require(r>=0,"missing weak price");
            verify(search,target,r,3,true);
            ++keepers;
            goal=bit(g.n)-1;
        }
        for(int a=0;a<g.n;a++) for(int b=0;b<a;b++) {
            int both=bit(a)|bit(b);
            if((goal&both)==both && (target&both)!=both && !(g.adj[a]&bit(b)))
                clauses.push_back({a,b});
        }
    }
    for(auto [a,b]:clauses) {
        Tree next=g;
        next.link(a,b);
        internal(i,base,next,target,visited);
    }
}
void checkInputs() {
    map<string,vector<string>> groups;
    string t,goal;
    int degree;
    while(cin>>t>>goal>>degree) {
        Tree g(t);
        require(sizeOf(g.adj[0])==degree,"root degree");
        groups[t].push_back(goal);
    }
    int count=0,seen[6]{};
    for(const auto &[code,goals]:groups) {
        Tree g(code),other(code);
        Forward base(g),chord(other);
        base.run(limit(g.n-12,true));
        for(const auto &text:goals) {
            int target=g.input(text);
            ++count;
            if(exchange(g,base,target,1,other,chord)) continue;
            bool matched=false;
            for(int i=0;i<6;i++) {
                if(tails[i].target!=text || g.n!=15) continue;
                if(equal(g.parent.begin()+1,g.parent.end(),tails[i].parents.begin())) {
                    matched=true;
                    seen[i]++;
                }
            }
            require(matched,"uncovered exchange");
        }
    }
    for(int k:seen) require(k==1,"missing residual");
    require(count==1658,"case count");
    cout<<"cases "<<count<<" groups "<<groups.size()<<" one "<<stats.one
        <<" two "<<stats.two<<" chords "<<stats.chords<<" searches "<<stats.searches
        <<" jumps "<<stats.steps<<" traces "<<stats.traces<<" residual 6\n";
}
} // namespace

int main(int argc,char **argv) {
    if(argc==2 && string(argv[1])=="--exchange") { checkInputs(); return 0; }
    require(argc==1,"options");
    for(int i=0;i<6;i++) {
        Tree g(15);
        for(int v=1;v<15;v++) {
            g.parent[v]=tails[i].parents.at(v-1);
            g.link(v,g.parent[v]);
        }
        int target=g.input(tails[i].target);
        external(i,g,target);
        set<vector<int>> visited;
        internal(i,g,g,target,visited);
        cout<<"tail "<<i+1<<" interior "<<visited.size()<<endl;
    }
    require(keepers==2 && rotations==84, "coverage");
    cout<<"rerootings "<<rotations<<" near";
    for(int h=1;h<=4;h++) cout<<" "<<missed[h]<<"/"<<near[h];
    cout<<" interior "<<inner<<" survivors "<<keepers<<" jumps "<<stats.steps
        <<" traces "<<stats.traces<<" max-out "<<stats.worstOut<<"\n";
}
