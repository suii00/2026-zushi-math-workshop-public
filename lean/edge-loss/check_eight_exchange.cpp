// C++17. Independent check of Save8 exceptions, based on check_exchange.cpp.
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
                require(n < 21 && (n==0 || p>=0), "bad tree");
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
        require(n>=15 && n<=21 && p==-1,"bad order");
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
          maxPrice(limit(8,true)), lab(4*bit(n)), buckets(maxPrice+1) {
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

    // Stop at an independent subset of 'goal' missing at most two points.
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
                if(goal>=0 && z==done && !(s&~goal) && sizeOf(s^goal)<=2) return s;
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
    int cases=0,one=0,two=0,chords=0,searches=0,traces=0,steps=0;
    int equals=0,rootLost=0,worstOut=0;
} stats;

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
    require(exact(p,b,power,goal&1),"overweight");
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
    if(!added || sizeOf(added)>2 || (added&1) || sizeOf(j)<sizeOf(target)-2 ||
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

bool exchange(const Tree &g, const Forward &base, int target, int mindepth, int power,
              Tree &augmented, Forward &chord) {
    vector<tuple<int,int,int,int>> candidates;
    for(int id:base.touched) if((id&3)==done) {
        int j=id>>2;
        if(base.lab[id].price>limit(power,target&1)) continue;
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
            int s=chord.run(limit(power,target&1),target);
            if(s<0) { fail.insert(edge); ok=false; break; }
            require(!(s&~target) && sizeOf(s^target)<=2,"bad subset");
            verify(chord,target,s,power);
            pass.insert(edge);
        }
        if(ok) {
            verify(base,target,j,power);
            ++stats.cases;
            if(number==1) ++stats.one;
            else ++stats.two;
            stats.chords+=count;
            return true;
        }
    }
    return false;
}

// For a failure at level zero, try each unselected root child that
// has no tree neighbour in the target but has an internal neighbour
// in it by maximality and the minimum-depth property.
int firstObstacles=0;
void firstCase(const Tree& g,int target,Tree& h,Forward& test) {
    require(sizeOf(g.adj[0])>=2 && g.n==15,"wrong level-zero tree");
    for(int v=g.adj[0]&~target;v;v&=v-1) {
        int y=first(v);
        if(g.adj[y]&target) continue;
        for(int t=target;t;t&=t-1) {
            h=g;
            h.link(y,first(t));
            int r=test.run(limit(1,target&1),target);
            require(r>=0 && !(r&~target) && sizeOf(r^target)<=2,"blocked child");
            verify(test,target,r,1);
            ++firstObstacles;
        }
        return;
    }
    require(false,"no unselected child");
}

// Each side vertex chooses its own attachment to one of the ancestors
// or to an earlier side vertex. Canonicalize unordered side subtrees.
string rooted(const vector<int>& parent,int i,int levels,const string& bottom) {
    vector<string> subs;
    for(int j=levels;j<int(parent.size());j++)
        if(parent[j]==i) subs.push_back(rooted(parent,j,levels,bottom));
    sort(subs.begin(),subs.end());
    string code="(";
    for(auto &s:subs) code+=s;
    if(i<levels) code+=i+1<levels ? rooted(parent,i+1,levels,bottom) : bottom;
    return code+")";
}
void attach(vector<int>& parent,int levels,int total,const string& bottom,set<string>& out) {
    int n=int(parent.size());
    if(n==total) { out.insert(rooted(parent,0,levels,bottom)); return; }
    for(int i=0;i<n;i++) {
        parent.push_back(i);
        attach(parent,levels,total,bottom,out);
        parent.pop_back();
    }
}

int reopened[4]{}, distinct[4]{};
void above(int levels,const string& code,int target) {
    set<string> grown;
    vector<int> parent(levels,-1);
    for(int k=1;k<=levels;k++) attach(parent,levels,levels+k,code,grown);
    for(auto &s:grown) {
        Tree g(s);
        int d=g.n-15;
        int leaves=bit(g.n)-1;
        for(int i=1;i<g.n;i++) leaves &= ~bit(g.parent[i]);
        vector<int> targets;
        for(int a=0;a<bit(d);a++) {
            int t=a | (target<<d);
            if((t&leaves)==leaves && g.independent(t)) targets.push_back(t);
        }
        require(!targets.empty(),"missing extended targets");
        ++distinct[levels];
        Forward finder(g);
        for(int t:targets) {
            int r=finder.run(limit(g.n-14,t&1),t);
            require(r>=0 && !(r&~t) && sizeOf(r^t)<=2,"ancestor target");
            verify(finder,t,r,g.n-14);
            ++reopened[levels];
        }
    }
}
} // namespace

int main() {
    string tree,goal;
    int row;
    using Key = pair<string,int>;
    map<string,vector<pair<int,int>>> byTree;
    map<Key,int> masks;
    int count[3]{}, deferred[3]{};
    while(cin>>row>>tree>>goal) {
        Tree g(tree);
        require(0<=row && row<=2,"unexpected row");
        int target=g.input(goal);
        auto& status=masks[{tree,target}];
        require(status==bit(row)-1,"missing earlier or duplicate row");
        status|=bit(row);
        byTree[tree].push_back({row,target});
        ++count[row];
    }
    require(cin.eof() && count[0]==466 && count[1]==48 && count[2]==1,"input counts");
    cout<<"trees "<<byTree.size()<<" cases "<<masks.size()<<" rows "<<count[0]
        <<" "<<count[1]<<" "<<count[2]<<endl;
    for(auto &[code,cases]:byTree) {
        Tree g(code),h(code);
        Forward base(g), chord(h);
        int maxPower=g.n-14;
        for(auto [k,t]:cases) maxPower=max(maxPower,g.n-14+k);
        base.run(limit(maxPower,true));
        for(auto [k,t]:cases) {
            int power=g.n-14+k;
            if(exchange(g,base,t,2*k+1,power,h,chord)) continue;
            ++deferred[k];
            require(g.n==15,"unexpected exception");
            if(!k) firstCase(g,t,h,chord);
            else if(k==1) { above(1,code,t); above(2,code,t); }
            else above(3,code,t);
        }
    }
    cout<<"exchanges "<<stats.cases<<" one "<<stats.one<<" two "<<stats.two
        <<" internal "<<stats.chords<<" first-edges "<<firstObstacles
        <<" deferred "<<deferred[0]<<" "<<deferred[1]<<" "<<deferred[2]<<endl;
    cout<<"grown trees "<<distinct[1]<<" "<<distinct[2]<<" "<<distinct[3]
        <<" targets "<<reopened[1]<<" "<<reopened[2]<<" "<<reopened[3]<<endl;
    cout<<"witnesses "<<stats.traces<<" jumps "<<stats.steps
        <<" equality "<<stats.equals<<" root-omissions "<<stats.rootLost
        <<" max-out "<<stats.worstOut<<endl;
    require(deferred[0]==1 && deferred[1]==3 && deferred[2]==1,"unexpected deferred counts");
    require(reopened[1]==3 && reopened[2]==45 && reopened[3]==134,"ancestor counts");
}
