// Problem 13. A terminal tree with two leaves and at least 19 vertices.
// See Fork12.md. Self-contained C++20. No external data.
// The bit at index i indicates an occupied vertex.
// Every test is sufficient. An unsuccessful bounded search only
// directs the checker to a different construction.
#include <tuple>
#include <algorithm>
#include <array>
#include <cstdint>
#include <bit>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;

namespace {
constexpr int kp0 = 18;

void require(bool ok) {
    if (!ok) throw logic_error("unverified case");
}

constexpr int pairCost = 233, unit = 144;
int power(int k) {
    require(0 <= k && k <= 10);
    int a = 0, b = 1;
    while (k--) { int next = a+b; b = a; a = next; }
    return a*pairCost + b*unit;
}
int lambda(int mask) { return mask & 1 ? pairCost : unit; }

// Test the order on differences x*phi+y exactly via 2*phi = 1+sqrt(5).
// The integer price is used both for searches and for sums of prices.
void verify_order() {
    for (int x = -160; x <= 160; ++x) for (int y = -160; y <= 160; ++y) {
        int a = x+2*y;
        bool le = x > 0 ? (a < 0 && 5*x*x <= a*a)
                         : (a <= 0 || a*a <= 5*x*x);
        require(le == (pairCost*x+unit*y <= 0));
    }
}

using Graph = vector<int>;
int bit(int i) { return 1 << i; }
int pc(int x) { return popcount(unsigned(x)); }
int ix(int x) { return countr_zero(unsigned(x)); }
void link(Graph& g, int i, int j) {
    require(i != j && !(g[i] & bit(j)));
    g[i] |= bit(j);
    g[j] |= bit(i);
}
Graph decode(const string& code) {
    Graph g;
    vector<int> path;
    for (char c : code) {
        if (c == '(') {
            int i = int(g.size());
            g.push_back(0);
            if (!path.empty()) link(g, i, path.back());
            path.push_back(i);
        } else path.pop_back();
    }
    return g;
}

// The children of a new root form a multiset of earlier, smaller trees.
vector<string> trees;
void generate(int limit, int first, int left, const string& built, bool allowLeaves = false) {
    if (!left) {
        trees.push_back("(" + built + ")");
        return;
    }
    for (int i = first; i < limit; ++i) {
        int size = int(trees[i].size()/2);
        if (size > left) break;
        // In the reduced trees a leaf can only be an only child.
        if (!allowLeaves && i == 0 && left > 1) continue;
        generate(limit, i, left-size, built+trees[i],allowLeaves);
    }
}

enum Mode { start, afterF, afterS, afterSS, ready, packed, lateF, donor };
// Six modes at every size. Three additional prices for the child tables.
struct Cell {
    unsigned owner:24, yes:4, no:4;
    unsigned short lo, hi;
};
struct ExtraPrices {
    unsigned short lo[3], hi[3];
};
vector<Cell> cache;
vector<ExtraPrices> priceCache;
int serial = 0;

struct Search {
    // When nonzero, the packed phase starts with exactly these sites
    // empty: they were used and cleared by the other branch.
    int hole=0;
    Graph g;
    int n, full, id;
    vector<vector<int>> takes;
    array<array<uint64_t,64>,5> masks;
    int flips[64];
    bool useMasks;
    void prepare(){
        uint64_t yes[30]{}, no[30]{};
        int count=0;
        useMasks=false;
        for(int i=0;i<n;i++) for(int t:takes[i]){
            if(count==64)return;
            uint64_t f=uint64_t(1)<<count;
            flips[count++]=bit(i)|t;
            yes[i]|=f;
            for(int r=t;r;r&=r-1)no[ix(r)]|=f;
        }
        for(int b=0;b<5;b++) {
            auto& F=masks[b];
            F[0]=count==64?~uint64_t(0):(uint64_t(1)<<count)-1;
            for(int j=0;j<6;j++){
                for(int i=0;i<bit(j);i++){
                    F[i+bit(j)]=F[i]&~no[6*b+j];
                    F[i]&=~yes[6*b+j];
                }
            }
        }
        useMasks=true;
    }

    explicit Search(const Graph& graph) :
        g(graph), n(int(g.size())), full(bit(n)-1), id(++serial), takes(n) {
        require(n <= 26 && id < bit(24));
        if(n<=kp0 && int(priceCache.size())<=full)priceCache.resize(full+1);
        if(int(cache.size())<=full)cache.resize(full+1);
        // takes[i] contains each pair that can jump onto i.
        for (int i = 0; i < n; ++i)
            for (int v = g[i]; v; v &= v-1) {
                int j = ix(v);
                for (int w = g[j] ^ bit(i); w; w &= w-1)
                    takes[i].push_back(bit(j) | (w & -w));
            }
        prepare();
    }

    // Search backwards. The first four modes give the exact words
    // empty, F, S, SS from a one-hole start. Their price is prepaid.
    // ready requires the two-letter prefix. packed starts full and
    // allows any word. In both cases c is the inclusive total budget.
    bool reach(int s, Mode mode, int c = 0) {
        auto& memo = cache[s];
        if (memo.owner != unsigned(id)) {
            memo = {unsigned(id),0,0,0,65535};
            if(n<=kp0)priceCache[s]={{0,0,0},{65535,65535,65535}};
        }
        if (mode < ready) {
            if (memo.yes & bit(mode)) return true;
            if (memo.no & bit(mode)) return false;
        } else if (mode == ready) {
            if(c>=memo.hi)return true;
            if(c<memo.lo)return false;
            // For the large direct searches a cut only forfeits a
            // candidate. Reuse success only on a completed witness.
            if(n>=22)memo.lo=c+1;
        } else {
            require(n<=kp0);
            if (c >= priceCache[s].hi[mode-packed]) return true;
            if (c < priceCache[s].lo[mode-packed]) return false;
        }
        require(!hole || mode==packed);
        bool ok = mode == start && pc(full ^ s) == 1;
        if (mode == afterF && (s & 1)) ok = reach(s ^ 1, start);
        if ((mode == afterS || mode == afterSS) && !(s & 1))
            for (int i = s & g[0]; i && !ok; i &= i-1)
                ok = reach(s ^ 1 ^ (i & -i), mode == afterS ? start : afterS);

        if (mode >= ready) {
            int base = mode == ready ? pairCost+unit : mode == lateF ? 2*pairCost+unit : 0;
            if (c < base) return false;
            if(mode==packed)ok=s==(full^hole);
            // Reserve an E or an R from a packed sibling. The adjusted
            // price includes an offset of one unit, removed by combine.
            else if(mode==donor) {
                int v=(full^s)^1;
                ok=(v==0 && c>=2*unit-pairCost) || ((v&g[0]) && !(v&(v-1)));
            }
            // This F occurs after a complete two-letter prefix.
            else if(mode==lateF) {
                if(s&1) ok=reach(s^1,ready,c-pairCost);
            }
            else {
                // Undo the last letter of SF, FS, FF or FE.
                if (s & 1) ok = reach(s ^ 1, afterS);
                else for (int i = s & g[0]; i && !ok; i &= i-1)
                    ok = reach(s ^ 1 ^ (i & -i), afterF);
                if (!ok && c >= 2*pairCost) ok = reach(s ^ 1, afterF);
            }
            // With an empty root, toggle it and a child: undo S or R
            // according as that child is occupied or empty. Toggling
            // the root alone undoes F or E, according to its occupancy.
            if (!ok && c >= base+unit && !(s & 1))
                for (int i = g[0]; i && !ok; i &= i-1)
                    ok = reach(s ^ 1 ^ (i & -i), mode, c-unit);
            if (!ok && c >= base+pairCost)
                ok = reach(s ^ 1, mode, c-pairCost);
        }
        // Reverse each possible last internal jump. The peg count rises.
        if (!ok && useMasks) {
            uint64_t legal = masks[0][s&63] & masks[1][s>>6&63] &
                             masks[2][s>>12&63] & masks[3][s>>18&63] & masks[4][s>>24];
            for(;legal && !ok;legal&=legal-1)
                ok=reach(s^flips[countr_zero(legal)],mode,c);
        } else for (int i = s; i && !ok; i &= i-1) {
            for (int t : takes[ix(i)]) if (!(t & s) && reach(s ^ (i & -i) ^ t, mode, c)) {
                ok = true;
                break;
            }
        }
        if(mode<ready) {
            if(ok) memo.yes|=bit(mode);
            else memo.no|=bit(mode);
        } else if(mode==ready) {
            if(ok)memo.hi=c;
            else memo.lo=c+1;
        } else if(ok)priceCache[s].hi[mode-packed]=c;
        else priceCache[s].lo[mode-packed]=c+1;
        return ok;
    }

    bool subset(int m, Mode mode, int c) {
        if(n>=24 && mode==ready) {
            for(int i=m;i;i&=i-1)for(int j=i&(i-1);j;j&=j-1)
                if(reach(m^(i&-i)^(j&-j),mode,c))return true;
        }
        for (int r = m; r; r &= r-1) if (reach(m ^ (r & -r), mode, c)) return true;
        if (reach(m, mode, c)) return true;
        if (n<24 || mode!=ready) for (int i = m; i; i &= i-1) for (int j = i&(i-1); j; j &= j-1)
            if (reach(m ^ (i&-i) ^ (j&-j), mode, c)) return true;
        return false;
    }

    template<class F> void independent(int avail, int chosen, F& visit) {
        if (!avail) { visit(chosen); return; }
        int i = ix(avail);
        avail ^= bit(i);
        independent(avail, chosen, visit);
        independent(avail & ~g[i], chosen | bit(i), visit);
    }
    template<class F> void targets(F visit) {
        int avail = full, chosen = 0;
        for (int i = 0; i < n; ++i) if (pc(g[i]) == (i != 0)) {
            chosen |= bit(i);
            avail &= ~(bit(i) | g[i]);
        }
        independent(avail, chosen, visit);
    }
};

// A marked leaf that is still a leaf after inserting a chord
// can be kept occupied, so its removal is a sufficient test.
bool withChord(const Graph& g, int m, int c) {
    int n=int(g.size());
    if(n>=22) {
        int leaves=0;
        for(int i=1;i<n;++i)if((m&bit(i))&&pc(g[i])==1) {
            int j=ix(g[i]);
            if(pc(g[j])>=2+(j!=0))leaves|=bit(i);
        }
        if(leaves){
            auto shrink=[&](int t) {
                int answer=0, k=0;
                for(int i=0;i<n;i++)if(!(leaves&bit(i))) {
                    if(t&bit(i))answer|=bit(k);
                    ++k;
                }
                return answer;
            };
            Graph h;
            for(int i=0;i<n;i++)if(!(leaves&bit(i)))h.push_back(shrink(g[i]));
            if(Search(h).subset(shrink(m),ready,c))return true;
        }
    }
    return Search(g).subset(m,ready,c);
}

struct Example { string code; int target; };
vector<string> sideTrees;

// If i has no selected neighbour in the tree, maximality forces
// either an edge to a selected vertex in the terminal subtree or,
// when detaching i would leave an unselected leaf, an obstruction
// to swapping its parent with its selected grandparent.
bool forced(Search& d, int m, int limit, int c) {
    vector<int> depth(d.n);
    for(int i=1;i<d.n;++i)depth[i]=depth[ix(d.g[i])]+1;
    auto test = [&](int i, int j) {
        Graph g = d.g;
        link(g,i,j);
        return withChord(g,m,c);
    };
    int forcedLeaves=0;
    for (int i = 1; i < d.n; ++i) {
        int p = ix(d.g[i]);
        if(m & (bit(i)|d.g[i]))continue;
        if(depth[i]<limit && (depth[i]+1<limit || pc(d.g[p])<=1+(p!=0)))continue;
        bool ok = true;
        int lastLeaf=0;
        if (pc(d.g[p]) == 1+(p != 0)) {
            if (depth[p] < limit || !(m & bit(ix(d.g[p])))) continue;
            int q=ix(d.g[p]);
            for (int t=m^bit(q);t&&ok;t&=t-1) {
                int j=ix(t);
                // Reattaching p to a non-leaf at q's depth makes
                // the selected unary q a leaf without changing depth.
                if(depth[j]<depth[q])continue;
                bool movable=pc(d.g[q])==1+(q!=0) && depth[j]==depth[q];
                if(movable && pc(d.g[j])>(j!=0))continue;
                if(test(p,j))continue;
                if(movable && !lastLeaf)lastLeaf=bit(j);
                else ok=false;
            }
        }
        for (int t = m; t && ok; t &= t-1) {
            int j=ix(t);
            if (depth[j]<depth[p]) continue;
            if (depth[j]==depth[p] && pc(d.g[p])>1+(p!=0)) continue;
            ok=test(i,j);
        }
        if(ok) {
            if(!lastLeaf || (lastLeaf&forcedLeaves))return true;
            forcedLeaves|=lastLeaf;
        }
    }
    return false;
}

// A second use of maximality. The unary x has an undominated child y.
// Moving all descendants of x to an outside neighbour of y can pay
// for moving x itself, or for attaching a second branch to x.
bool delayed(Search& d,int m,int limit,int c) {
    const auto& g=d.g;
    vector<int> depth(d.n), count(d.n,1);
    for(int i=1;i<d.n;i++)depth[i]=depth[ix(g[i])]+1;
    for(int i=d.n-1;i>0;i--)count[ix(g[i])]+=count[i];
    // Preorder indices of each subtree form an interval.
    auto below=[&](int x){return (bit(count[x])-1)<<x;};
    struct Option{int x,targets,ends,gain,cost;};
    vector<Option> before;
    vector<pair<int,int>> obligations;
    auto chord=[&](int i,int j){
        auto h=g;
        link(h,i,j);
        return withChord(h,m,c);
    };
    for(int x=1;x<d.n;x++) {
        if(depth[x]<limit || pc(g[x])!=2 || (m&bit(x)))continue;
        int q=ix(g[x]), y=ix(g[x]^bit(q));
        if(m&(g[y]|bit(y)))continue;
        if(!(m&bit(q)) && pc(g[q])==1+(q!=0))continue;
        int targets=m&bit(q);
        for(int t=m&~bit(q);t;t&=t-1)
            if(!chord(x,ix(t)))targets|=t&-t;
        if(!targets || (targets&below(x)))continue;
        int ends=0, maxDepth=limit-2;
        for(int t=m;t;t&=t-1)if(!chord(y,ix(t))){
            ends|=t&-t;
            maxDepth=max(maxDepth,depth[ix(t)]);
        }
        if(ends&below(x))continue;
        int gain=(depth[y]-1-maxDepth)*count[y];
        // Move a selected leaf under x after detaching y.
        // No change of targets is necessary.
        for(int t=targets;t;t&=t-1){
            int w=ix(t);
            if(!w||pc(g[w])!=1 || (ends&bit(w)))continue;
            int a=ix(g[w]);
            if(pc(g[a])==1+(a!=0))continue;
            if(gain>depth[x]+1-depth[w])targets^=bit(w);
        }
        // With no possible neighbour left x violates maximality.
        if(!targets)return true;
        if(pc(targets)>2)continue;
        // A maximum over endpoints allows unequal endpoint depths.
        int cost=0;
        for(int t=targets;t;t&=t-1)
            cost=max(cost,depth[ix(t)]+1-depth[x]);
        if(pc(targets)==1){
            if(gain>cost)return true;
            // If y could attach outside, the single exchange would
            // work. With one remaining endpoint its edge is forced.
            if(d.n<=22 && (depth[y]-limit+1)*count[y]>cost && pc(ends)==1) {
                int j=ix(ends);
                for(auto [v,k]:obligations) {
                    auto h=g;
                    link(h,y,j);
                    link(h,v,k);
                    if(withChord(h,m,c))return true;
                }
                obligations.push_back({y,j});
            }
            continue;
        }

        for(auto a:before)if(a.targets==targets){
            if((below(x)&below(a.x)) || (ends&below(a.x)) || (a.ends&below(x)))continue;
            if(ix(g[a.x])==q && !(m&bit(q)) && pc(g[q])<3+(q!=0))continue;
            if(gain+a.gain<=cost+a.cost)continue;
            // An edge between the two new leaves lets one become
            // the parent of the other, with no exchange of targets.
            if(gain>(depth[x]+1-depth[a.x])*count[a.x] ||
               a.gain>(depth[a.x]+1-depth[x])*count[x])return true;
        }
        before.push_back({x,targets,ends,gain,cost});
    }
    return false;
}

int singles[32][4]{};
bool shortWord(Search& d, int m) {
    for (Mode mode : {start,afterF,afterS,afterSS}) {
        if (d.subset(m,mode,0)) {
            ++singles[d.n][mode];
            return true;
        }
    }
    return false;
}

using Costs = array<int,12>;
using Group = map<Costs,vector<Example>>;
Group groups[32];
Costs worst[32];
int smallCount = 0;

void small(Search& d, const string& code, int m) {
    ++smallCount;
    Costs price{};
    for (int idx = 0; idx < 12; ++idx) {
        int row=idx%6;
        auto test = [&](int c) {
            auto run = [&](Mode mode) {
                if (row >= 4) return d.subset(m, mode, c);
                if (row >= 2) for (int r = m; r; r &= r-1)
                    if (d.reach(m ^ (r&-r), mode, c)) return true;
                return d.reach(m,mode,c);
            };
            if(idx>=6)return run(row&1?lateF:donor);
            return ((row & 1) && run(ready)) || run(packed);
        };
        int lo = -1, hi = 140*unit;
        if (d.n >= 12) {
            // Use only selected rows, with a cap on the search.
            if (row < (d.n <= 13 ? 0 : d.n<=15?2:3) || !test(hi)) {
                worst[d.n][idx] = price[idx] = 100000;
                continue;
            }
        } else if(!test(hi)){worst[d.n][idx]=price[idx]=100000;continue;}
        while (hi-lo > 1) {
            int mid = (hi+lo)/2;
            if (test(mid)) hi = mid;
            else lo = mid;
        }
        price[idx] = hi;
        worst[d.n][idx] = max(worst[d.n][idx], hi);
    }
    groups[d.n][price].push_back({code,m});
}

// Allocate at most one hole and at most two omissions in total.
// Entries 0..5 are ordinary prices (including completed transfers).
// Entries 6..11 retain a reserved donor (even) or a late F (odd).
// Closing a transfer removes the one-unit offset of the donor.
constexpr int inf = 10000000;
Costs combine(Costs a, Costs b) {
    Costs result;
    result.fill(inf);
    for (int i = 0; i < 6; ++i) for (int j = 0; j+i < 6; ++j) if (!(i & j & 1))
    {
        result[i+j] = min(result[i+j], a[i]+b[j]);
        if ((i+j)&1) {
            result[i+j]=min(result[i+j],a[i+6]+b[j+6]-unit);
            result[i+j+6]=min(result[i+j+6],(i&1)?a[i+6]+b[j]:a[i]+b[j+6]);
        } else result[i+j+6]=min({result[i+j+6],a[i]+b[j+6],a[i+6]+b[j]});
    }
    return result;
}

Costs initial(){ Costs c{}; for(int i=6;i<12;++i)c[i]=100000; return c; }
using Lists = vector<const vector<Example>*>;

map<string,vector<int>> todo;
void cases(const Lists& lists, int i, const string& code, int m, bool rootAllowed, bool requireOne) {
    if (i < int(lists.size())) {
        for (const auto& e : *lists[i]) {
            int offset = 1 + int(code.size()/2);
            cases(lists, i+1, code+e.code, m | (e.target << offset),
                  rootAllowed && !(e.target & 1),requireOne);
        }
        return;
    }
    string full = "(" + code + ")";
    if(requireOne && !rootAllowed)return;

    if(!requireOne)todo[full].push_back(m);
    if (rootAllowed) todo[full].push_back(m+1);
}

// If only an upper bound is known, allow for the possibility that
// the optimum is an integral number of single requests, all R.
bool trouble(int n, int value, bool upper) {
    if (value > power(n-kp0-1)+unit) return true;
    if (!upper && value % unit != 0) return false;
    return (n == kp0+4 && value >= 4*unit) || (n == kp0+5 && value >= 7*unit) ||
           (n == kp0+6 && value >= 11*unit);
}
void profile(int n, const vector<int>& parts, Lists& lists, Costs sum) {
    int i = int(lists.size());
    if (i == int(parts.size())) {
        if (trouble(n,sum[5],false)) {
            bool requireOne = sum[5]<=power(n-kp0-1)+pairCost &&
                (sum[5]%unit!=0 || n>=25 || sum[5]<(n==22?4:n==23?7:11)*unit);
            cases(lists,0,"",0,true,requireOne);
        }
        return;
    }
    for (const auto& [price,list] : groups[parts[i]]) {
        auto s = combine(sum,price), upper = s;
        for (int k = i+1; k < int(parts.size()); ++k) upper = combine(upper,worst[parts[k]]);
        if (trouble(n,upper[5],true)) {
            lists.push_back(&list);
            profile(n,parts,lists,s);
            lists.pop_back();
        }
    }
}
// For the last 19 vertices of a path, add one final tie breaker:
// maximise the depth sum of the selected vertices. Keep the tree
// for depth tests even when legal jumps may use extra graph edges.
int branches[5]{};
bool later(Search& d,const Graph& g, int m, int depthLimit, int c, int left) {
    ++branches[left];
    const int n=d.n;
    vector<int> depth(n), candidates;
    for (int i = 1; i < n; ++i) depth[i] = depth[ix(g[i])] + 1;
    vector<int> eligible;
    for (int i = n-1; i > 0; --i) if (!(m & bit(i)) && depth[i] >= depthLimit) {
        int x = ix(g[i]);
        if (!(m & bit(x)) && pc(g[x]) == 2-(x==0)) {
            if (depth[x] < depthLimit || !(m & bit(ix(g[x])))) continue;
        }
        eligible.push_back(i);
        candidates.push_back(bit(i));
    }
    for (int i : eligible) for (int j : eligible)
        if (j < i && !(g[i] & bit(j))) candidates.push_back(bit(i) | bit(j));

    // A larger independent set contradicts maximality. A tie must
    // retain every leaf and improve the extremal choice of marks.
    auto cmp=[&](int j){
        if(pc(j)!=pc(m)) return pc(j)>pc(m);
        int degree=0,delta=0;
        for(int i=0;i<n;i++){
            int q=((j>>i)&1)-((m>>i)&1);
            int children=pc(g[i])-(i!=0);
            if(!children&&q)return false;
            degree+=children*q;
            delta+=depth[i]*q;
        }
        return degree?degree>0:delta>0;
    };
    vector<int> good(n), bad(n);
    vector<pair<int,int>> best;
    auto chord = [&](int i, int j) {
        if (good[i] & bit(j)) return true;
        if (bad[i] & bit(j)) return false;
        auto h = d.g;
        link(h, i, j);
        bool yes = withChord(h,m,c);
        auto& table = yes ? good : bad;
        table[i] |= bit(j);
        table[j] |= bit(i);
        return yes;
    };

    for (int add : candidates) {
        int allowed = m;
        for (int t = add; t; t &= t-1) allowed &= ~g[ix(t)];
        if (pc(allowed)+pc(add) < pc(m)-2) continue;
        for (int old = allowed; ; old = (old-1) & allowed) {
            int j = old | add;
            if (cmp(j) || (pc(j) >= pc(m)-2 && d.reach(j, ready, c))) {
                bool ok = true;
                // If this candidate does not settle the case, at least
                // one edge in its blocker list must be present.
                vector<pair<int,int>> blocked;
                auto check=[&](int a,int b){
                    if(d.g[a]&bit(b))return false;
                    if(chord(a,b))return true;
                    if(!left)return false;
                    blocked.emplace_back(min(a,b),max(a,b));
                    return blocked.size()<=3;
                };
                for (int t = add; t && ok; t &= t-1) {
                    int y = ix(t), x = ix(g[y]);
                    // Internal edges invalidating the new independent set.
                    for (int v = j ^ bit(y); v && ok; v &= v-1)
                        if(depth[ix(v)]>=depth[x])ok = check(y, ix(v));
                    if (!(m & bit(x)) && pc(g[x]) == 2-(x==0)) {
                        // Also test every possible internal obstacle to q -> x.
                        int q = ix(g[x]);
                        for (int v = m ^ bit(q); v && ok; v &= v-1) {
                            int j=ix(v);
                            if(depth[j]<depth[q])continue;
                            if(pc(g[q])==1+(q!=0) && depth[j]==depth[q] &&
                               pc(g[j])>(j!=0))continue;
                            ok=check(x,j);
                        }
                    }
                }
                if(ok){
                    if(blocked.empty())return true;
                    if(best.empty()||blocked.size()<best.size())best=blocked;
                }
            }
            if (!old) break;
        }
    }
    if(best.empty())return false;
    for(auto [a,b]:best){
        auto h=d.g;
        link(h,a,b);
        Search f(h);
        if(!f.subset(m,ready,c)&&!later(f,g,m,depthLimit,c,left-1))return false;
    }
    return true;
}



string arm(int n) {return string(n,'(')+string(n,')');}
string forked(int p,int q,int n){
 int h=n-p-q;
 return string(h,'(')+arm(p)+arm(q)+string(h,')');
}
void prep(){
 for(int i=1;i<=kp0;++i){
    string code=arm(i);
    Search d(decode(code));
    d.targets([&](int m){small(d,code,m);});
 }
}

// Split two long branches after borrowing one or two vertices across
// a hypothetical edge. The first branch must use the ready prefix.
// The second can use any word, beginning in the resulting state.
using Prices=array<int,3>;
constexpr int INF=100000;

int created=0;
Prices price(Graph g,int init,int goal,bool open){
    // Key full graph, initial mask of missing pegs, final subset mask
    // open = requires ready, any one-hole start. Else initial state exact.
    static map<tuple<Graph,int,int,bool>,Prices> memo;
    auto& p=memo[{g,init,goal,open}];
    if(p[0])return p;
    created++;
    Search d(g);
    d.hole=init;
    auto mode=open?ready:packed;
    for(int i=0;i<=2;i++){
        auto solve=[&](int c){
            if(i==2)return d.subset(goal,mode,c);
            if(i)for(int r=goal;r;r&=r-1)if(d.reach(goal^(r&-r),mode,c))return true;
            return d.reach(goal,mode,c);
        };
        int lo=-1,hi=i?min(50*unit,p[i-1]):50*unit;
        if(!solve(hi)){p[i]=INF;continue;}
        while(hi>lo+1){int mid=(hi+lo)/2;if(solve(mid))hi=mid;else lo=mid;}
        p[i]=hi;
    }
    return p;
}
bool paired(int p,int q,int m,int u,int v,int row){
    int n=p+q+1;
    int c=power(n-19+max(0,row-1))+(m&1?unit:pairCost);
    auto fits=[&](Prices a,Prices b){return min({a[0]+b[2],a[1]+b[1],a[2]+b[0]})<=c;};
    Graph a=decode(arm(p)),b=decode(arm(q));
    int left=(m>>1)&(bit(p)-1),right=(m>>(p+1));
    if(u>v)swap(u,v);
    if(u==0&&v)return false;
    if(!v||v<=p||u>p){
        if(v){
            if(v<=p)link(a,u-1,v-1);
            else link(b,u-p-1,v-p-1);
        }
        return fits(price(a,0,left,true),price(b,0,right,false))||
            fits(price(b,0,right,true),price(a,0,left,false));
    }
    u-=1;v-=p+1;
    auto cross=[&](Graph x,Graph y,int l,int r,int au,int bv){
        int h=int(x.size());
        if(h>=17)return false;
        x.emplace_back(0);x.emplace_back(0);
        link(x,h,au);link(x,h,h+1);
        for(int t=y[bv];t;t&=t-1){
            auto z=price(y,bit(bv)|(t&-t),r,false);
            if(z[2]<=c && fits(price(x,0,l,true),z))return true;
        }
        x[h]=bit(au);x.pop_back();
        auto z=price(y,bit(bv),r,false);
        return z[2]<=c && fits(price(x,0,l,true),z);
    };
    return cross(a,b,left,right,u,v)||cross(b,a,right,left,v,u);
}
bool bridgeForced(int p,int q,int m,int row){
    int n=p+q+1;
    Graph g=decode(forked(p,q,n));
    vector<int> dep(n);
    for(int i=1;i<n;i++)dep[i]=dep[ix(g[i])]+1;
    for(int y=1;y<n;y++)if(!(m&(g[y]|bit(y)))&&dep[y]>row){
        int x=ix(g[y]);
        int t=m;
        if(x>0){
            if(dep[x]<=row||!(m&bit(ix(g[x]))))continue;
            int z=ix(g[x]);
            for(t=m^bit(z);t;t&=t-1){
                int w=ix(t);
                if(dep[w]<dep[z])continue;
                if(z>0&&dep[w]==dep[z]&&pc(g[w])>1)continue;
                if(!paired(p,q,m,x,w,row))break;
            }
            if(t)continue;
        }
        for(t=m;t;t&=t-1){
            int w=ix(t);
            if(dep[w]<=dep[x] && x==0)continue;
            if(dep[w]<dep[x])continue;
            if(!paired(p,q,m,y,w,row))break;
        }
        if(!t)return true;
    }
    return false;
}

// Assemble the alternatives for all goals before changing the graph.
// For each candidate the clause is the set of edges that could
// prevent this solution. A smaller clause subsumes a larger one.
using E=pair<int,int>;
using Clause=vector<E>;
struct Goal { int m,row,c; vector<Clause> clauses; };
template<class Func> vector<Clause> options(Func reach, const Graph& g, int m,int limit,bool leaves=false){
    int n=int(g.size());
    vector<int> dep(n), elig, adds;
    for(int i=1;i<n;i++)dep[i]=dep[ix(g[i])]+1;
    for(int y=n-1;y>0;y--)if(!(m&bit(y))&&dep[y]>=limit){
        int x=ix(g[y]);
        if(!(m&bit(x))&&pc(g[x])==2-(x==0)){
            if(dep[x]<limit || !(m&bit(ix(g[x]))))continue;
        }
        elig.push_back(y);
        adds.push_back(bit(y));
    }
    for(int y:elig)for(int z:elig)
        if(y<z && !(g[y]&bit(z)))adds.push_back(bit(y)|bit(z));
    auto cmp=[&](int j){
        if(pc(j)!=pc(m))return pc(j)>pc(m);
        int degree=0,delta=0;
        for(int i=0;i<n;i++){
            int q=((j>>i)&1)-((m>>i)&1);
            int children=pc(g[i])-(i!=0);
            if(!children&&q)return false;
            degree+=children*q;
            delta+=dep[i]*q;
        }
        return degree?degree>0:delta>0;
    };
    vector<Clause> kept;
    for(int add:adds){
        int allowed=m;
        for(int r=add;r;r&=r-1)allowed&=~g[ix(r)];
        if(pc(allowed)+pc(add)<pc(m)-2)continue;
        for(int old=allowed;;old=(old-1)&allowed) {
            int j=old|add;
            if(pc(j)>=pc(m)-2 && (cmp(j)||reach(j))) {
                Clause blocked;
                auto check=[&](int a,int b){blocked.emplace_back(min(a,b),max(a,b));};
                for(int t=add;t;t&=t-1) {
                    int y=ix(t),x=ix(g[y]);
                    if(leaves)check(y,n);
                    for(int v=j^bit(y);v;v&=v-1) {
                        int z=ix(v);
                        if(dep[z]<dep[x])continue;
                        if((add&bit(z))&&dep[y]<dep[ix(g[z])])continue;
                        if(!(m&bit(x))&&pc(g[x])>2-(x==0)&&dep[z]==dep[x]&&(m&bit(z)))continue;
                        check(y,z);
                    }
                    if(!(m&bit(x))&&pc(g[x])==2-(x==0)){
                        int q=ix(g[x]);
                        if(leaves)check(x,n);
                        for(int v=m^bit(q);v;v&=v-1){
                            int z=ix(v);
                            if(dep[z]<dep[q])continue;
                            if(pc(g[q])==1+(q!=0)&&dep[z]==dep[q]&&pc(g[z])>(z!=0))continue;
                            check(x,z);
                        }
                    }
                }
                if(blocked.empty())return {{}};
                sort(blocked.begin(),blocked.end());
                blocked.erase(unique(blocked.begin(),blocked.end()),blocked.end());
                if(none_of(kept.begin(),kept.end(),[&](auto& t){
                    return includes(blocked.begin(),blocked.end(),t.begin(),t.end());})){
                    erase_if(kept,[&](auto&t){return includes(t.begin(),t.end(),blocked.begin(),blocked.end());});
                    kept.push_back(blocked);
                }
            }
            if(!old)break;
        }
    }
    stable_sort(kept.begin(),kept.end(),[](auto&a,auto&b){return a.size()<b.size();});
    return kept;
}
int H[]={0,0,pairCost,pairCost+unit,2*pairCost,2*pairCost+2*unit,9*unit,10*unit};
struct State { string code; int goal, left; };
vector<State> restore(string code,int m,int left) {
    vector<State> ans;
    for (const string& t : sideTrees) {
        int a = int(t.size()/2)-1;
        if (a > left) break;
        Graph g = decode(t);
        for (int u = 0; u < bit(a+1); ++u) {
            if (u & m & 1) continue;
            bool ok = true;
            for (int i = 0; i <= a; ++i) {
                if ((u & bit(i)) && (u & g[i])) ok = false;
                if (i && pc(g[i]) == 1 && !(u & bit(i))) ok = false;
            }
            if (!ok) continue;
            string tree = t.substr(0,t.size()-1)+code+")";
            int goal = (m << (a+1)) | u;
            ans.push_back({tree,goal,left-a});
        }
    }
    return ans;
}
// For the last 19 vertices of a longest path, allow any number of
// additional leaves. See Caterpillar12.md. A virtual extra leaf
// adjacent to x is represented by the pair (x,19).
using LeafCase = tuple<int,int,int>;  // power, row, path target
void caterpillar(){
    const auto g=decode(arm(19));
    Search d(g);
    map<LeafCase,vector<Clause>> tasks;
    int initial=0;
    d.targets([&](int m){
        ++initial;
        if(shortWord(d,m))return;
        for(int k=3;k<=7;k++){
            int c=power(k)+lambda(m);
            if(d.subset(m,ready,c))return;
            require(k<7);
            // k=1+A+max(0,r-1) with A>=2.
            for(int r=0;r<=k-2;r++)if(r!=1)
                tasks[{k,r,m}]=options([&](int j){return d.reach(j,ready,c);},g,m,r+1,true);
        }
    });
    map<E,vector<LeafCase>> jobs;
    for(const auto&[t,clauses]:tasks){
        auto [k,r,m]=t;
        for(const auto& cl:clauses)for(auto e:cl)jobs[e].push_back(t);
        // Each actual unselected parent is itself a possible
        // endpoint of the edge to a marked additional leaf.
        for(int z=0;z<18;z++)if(!(m&bit(z)))jobs[{z,19}].push_back(t);
    }
    map<LeafCase,vector<E>> bad;
    int count=0;
    for(auto&[e,ids]:jobs){
        Graph h=g;
        if(e.second==19)h.emplace_back(0);
        link(h,e.first,e.second);
        Search f(h);
        sort(ids.begin(),ids.end());
        ids.erase(unique(ids.begin(),ids.end()),ids.end());
        for(auto t:ids){
            auto [k,r,m]=t;
            int goal=e.second==19?m|bit(19):m;
            if(!f.subset(goal,ready,power(k)+lambda(m)))bad[t].push_back(e);
        }
        count+=int(ids.size());
    }
    cout<<"path "<<initial<<" tasks "<<tasks.size()<<" graphs "<<jobs.size()
        <<" probes "<<count<<endl;
    int sets=0,choices=0,treesChecked=0,direct=0;
    for(const auto&[t,clauses]:tasks){
        auto [k,r,m]=t;
        auto covered=[&](int endpoints){
            for(const auto& cl:clauses){
                bool blocked=false;
                for(auto e:cl)if(find(bad[t].begin(),bad[t].end(),e)!=bad[t].end()){
                    if(e.second!=19 || (endpoints&bit(e.first)))blocked=true;
                }
                if(!blocked)return true;
            }
            return false;
        };
        if(covered(bit(19)-1))continue;
        ++sets;
        int a=k-1-max(0,r-1);
        require(a==2 || a==3);
        int possible=0;
        for(auto e:bad[t])if(e.second==19)possible|=bit(e.first);
        auto check=[&](int x,int y,int z){
            ++choices;
            // A leaf under i is at depth i+1. An obstructing
            // endpoint must be at i, i+1 or i+2.
            int loc=bit(x)|bit(y)|(z<0?0:bit(z));
            if(covered(loc|(loc<<1)|(loc<<2)))return;
            ++treesChecked;
            string s=arm(19);
            int goal=m;
            for(int p:{z,y,x})if(p>=0){
                require(!(goal&bit(p)));
                s.insert(p+1,"()");
                goal=(goal&(bit(p+1)-1))|bit(p+1)|((goal&-bit(p+1))<<1);
            }
            Search f(decode(s));
            int c=power(k)+lambda(goal);
            if(f.subset(goal,ready,c)){++direct;return;}
            require(later(f,f.g,goal,r+1,c,4)||forced(f,goal,r+1,c)||delayed(f,goal,r+1,c));
        };
        for(int i=possible;i;i&=i-1)
            for(int j=i;j;j&=j-1)
                if(a==2)check(ix(i),ix(j),-1);
                else for(int v=j;v;v&=v-1)check(ix(i),ix(j),ix(v));
    }
    cout<<"remaining "<<sets<<" placements "<<choices<<" trees "<<treesChecked
        <<" direct "<<direct<<endl;
}

using TaskMap = map<pair<string,int>,vector<int>>;
TaskMap pending;
int stats[32][6]{}, layered[4][3]{};

// A failed certificate here is resolved by adding an ancestor with
// its entire side forest. All remaining budgets use the actual
// remaining number l of side vertices.
void extraLevels(){
    for(int level=0;level<=3;level++){
        TaskMap next;
        for(auto&[key,gs]:pending){
            auto&[tree,l]=key;
            Search d(decode(tree));
            require(l>=0 && l<=5);
            sort(gs.begin(),gs.end());
            gs.erase(unique(gs.begin(),gs.end()),gs.end());
            vector<int> rem;
            auto cost=[&](int m){return power(d.n-kp0+l)+lambda(m)-H[l];};
            for(int m:gs){
                ++layered[level][0];
                if(!d.subset(m,ready,cost(m)))rem.push_back(m);
            }
            for(int m:rem){
                ++layered[level][1];
                int c=cost(m);
                if(forced(d,m,l+1,c)||delayed(d,m,l+1,c)||
                   later(d,d.g,m,l+1,c,4))continue;
                ++layered[level][2];
                if(level==3)cout<<"unresolved "<<tree<<" "<<m<<" "<<l<<endl;
                require(level<3);
                for(auto& a:restore(tree,m,l))
                    next[{a.code,a.left}].push_back(a.goal);
            }
        }
        cout<<"level "<<level;
        for(int count:layered[level])cout<<" "<<count;
        cout<<endl;
        pending.swap(next);
        if(pending.empty())break;
    }
}

void test(const string& code,vector<int> goals) {
    Graph g=decode(code);
    Search d(g);
    int n=d.n;
    vector<Goal> active, residual;
    for(int row:{0,2,3,4,5,6,7,8}){
        vector<int> more;
        for(int m:goals){
            int c=power(n-kp0+max(0,row-1))+lambda(m);
            if(d.subset(m,ready,c))continue;
            if(n<=20 && row==0 && shortWord(d,m))continue;
            more.push_back(m);
            ++stats[n][2];
            require(row<8);
            auto clauses=options([&](int j){return d.reach(j,ready,c);},g,m,row+1);
            if(clauses.empty())residual.push_back({m,row,c,{}});
            else if(!clauses[0].empty())active.push_back({m,row,c,std::move(clauses)});
        }
        goals.swap(more);
        if(goals.empty())break;
    }
    stats[n][3]+=int(active.size());
    while(!active.empty()){
        map<E,vector<int>> jobs;
        for(int i=0;i<int(active.size());i++)
            for(auto e:active[i].clauses[0]) jobs[e].push_back(i);
        vector<Clause> bad(active.size());
        for(auto&[e,ids]:jobs){
            Graph h=g;
            link(h,e.first,e.second);
            Search f(h);
            for(int i:ids){
                auto& a=active[i];
                if(!f.subset(a.m,ready,a.c))bad[i].push_back(e);
            }
        }
        vector<Goal> next;
        for(int i=0;i<int(active.size());i++)if(!bad[i].empty()){
            Goal& a=active[i];
            erase_if(a.clauses,[&](auto&t){
                for(auto e:bad[i])if(find(t.begin(),t.end(),e)!=t.end())return true;
                return false;
            });
            if(a.clauses.empty())residual.push_back(std::move(a));
            else next.push_back(std::move(a));
        }
        active.swap(next);
    }
    stats[n][4]+=int(residual.size());
    for(auto& a:residual){
        if(forced(d,a.m,a.row+1,a.c)||delayed(d,a.m,a.row+1,a.c)||
           later(d,d.g,a.m,a.row+1,a.c,4))continue;
        ++stats[n][5];
        require(a.row<=5);
        if(a.row==2)pending[{code,1}].push_back(a.m);
        pending[{code,a.row}].push_back(a.m);
    }
}

// Integer upper bounds for each of the two assignments of omissions.
// For p=16..18 the packed price follows by a one-step lift.
void big(){
    constexpr int full[]={0,0,0,0,0,0,0,0,0,20,31,49,78};
    constexpr int omit[]={0,0,0,0,0,0,0,0,0,10,14,21,32,50,79,126,206,335,544};
    constexpr int ready1[]={0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,31,49,78,125};
    constexpr int ready2[]={0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,6,9,13,20};
    for(int i=9;i<=18;++i){
        if(i<=12)require(worst[i][0]<=unit*full[i]);
        if(i<=15)require(worst[i][2]<=unit*omit[i]);
        else require(16181*(omit[i-1]+1)<=10000*omit[i]);
        if(i>=14){
            require(worst[i][3]<=unit*ready1[i]);
            require(worst[i][5]<=unit*ready2[i]);
        }
    }
    // Lucas numbers L_k satisfy phi^k = L_k - (-phi)^(-k).
    int lucas[19]={2,1};
    for(int i=2;i<=18;++i)lucas[i]=lucas[i-1]+lucas[i-2];
    for(int p=9;p<=18;++p)for(int q=max(p,27-p);q<=18;++q) {
        int a=omit[p]+ready1[q];
        if(p<=12)a=min(a,full[p]+ready2[q]);
        require(a<=lucas[p+q-kp0]);
    }
}
void run(int n){
    int types=0;
    for(int p=1;p<=min(kp0,(n-1)/2);++p)
    for(int q=n==19?p:max(p,n-1-p);q<=min(kp0,n-1-p);++q){
        ++types;
        string code=forked(p,q,n);
        vector<int> goals;
        if(n<=21){
            Search d(decode(code));
            d.targets([&](int m){goals.push_back(m);});
        }else{
            vector<int> parts{p,q};
            Lists ls;
            if(trouble(n,combine(worst[p],worst[q])[5],true))
                profile(n,parts,ls,initial());
            goals=todo[code];
            require(todo.size()==1);
            todo.clear();
        }
        stats[n][0]+=int(goals.size());
        if(n>=25){
            erase_if(goals,[&](int m){
                for(int row:{0,2,3,4}){
                    if(n-19+max(0,row-1)>10)return false;
                    if(paired(p,q,m,0,0,row))return true;
                    if(!bridgeForced(p,q,m,row))return false;
                }
                return false;
            });
        }
        stats[n][1]+=int(goals.size());
        if(!goals.empty())test(code,goals);
    }
    cout<<"size "<<n<<" "<<types;
    for(int v:stats[n])cout<<" "<<v;
    cout<<endl;
}
}
int main(int argc,char** argv){
    require(argc==2);
    string mode=argv[1];
    verify_order();
    if(mode=="leaves"){caterpillar();return 0;}
    for(int n=1;n<=6;++n)generate(int(trees.size()),0,n-1,"",true);
    sideTrees.swap(trees);
    require(sideTrees.size()==37);
    if(mode=="19-21"){
        for(int n=19;n<=21;++n)run(n);
    }else{
        require(mode=="22-24" || mode=="25-27");
        prep();
        big();
        cout<<"profiles "<<smallCount<<endl;
        int first=mode=="22-24"?22:25;
        for(int n=first;n<=first+2;++n)run(n);
    }
    cout<<"borrow "<<created<<endl;
    extraLevels();
}
