// Problem 13. Two omissions and a saving of eleven for a three-peg loss.
// Based on save_ten.cpp. See Save11.md for the reductions used here.
// C++20, no external data. A set bit is an occupied vertex.
// Every success is a sufficient condition. A failure of a restricted
// search is only a reason to try another construction.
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
constexpr int kp0 = 17;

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
        require(n <= 25 && id < bit(24));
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
            if(n>=21)memo.lo=c+1;
        } else {
            require(n<=kp0);
            if (c >= priceCache[s].hi[mode-packed]) return true;
            if (c < priceCache[s].lo[mode-packed]) return false;
        }
        bool ok = mode == start && pc(full ^ s) == 1;
        if (mode == afterF && (s & 1)) ok = reach(s ^ 1, start);
        if ((mode == afterS || mode == afterSS) && !(s & 1))
            for (int i = s & g[0]; i && !ok; i &= i-1)
                ok = reach(s ^ 1 ^ (i & -i), mode == afterS ? start : afterS);

        if (mode >= ready) {
            int base = mode == ready ? pairCost+unit : mode == lateF ? 2*pairCost+unit : 0;
            if (c < base) return false;
            if (mode == packed) ok = s == full;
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

// New vertices have to be deep enough to use minimality of the sum
// of depths, even if an unselected parent becomes a new leaf.
int exchange(Search& d, int m, int depthLimit, int c, bool pairTest=false) {
    const auto& g = d.g;
    const int n = d.n;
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

    vector<int> good(n), bad(n);
    vector<pair<int,int>> mandatory;
    auto chord = [&](int i, int j) {
        if (good[i] & bit(j)) return true;
        if (bad[i] & bit(j)) return false;
        auto h = g;
        link(h, i, j);
        bool yes = Search(h).subset(m, ready, c);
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
            if (pc(j) >= pc(m)-2 && d.reach(j, ready, c)) {
                bool ok = true;
                // If only one internal chord remains possible, an
                // unsuccessful position requires that chord. Two
                // different such chords can then be used together.
                pair<int,int> only{-1,-1};
                auto check=[&](int a,int b){
                    if(chord(a,b))return true;
                    if(!pairTest)return false;
                    pair<int,int> e{min(a,b),max(a,b)};
                    if(only.first<0)only=e;
                    return only==e;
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
                if(ok && only.first<0) return pc(add);
                if(ok && find(mandatory.begin(),mandatory.end(),only)==mandatory.end()){
                    for(auto [a,b]:mandatory){
                        auto h=g;
                        link(h,a,b);
                        link(h,only.first,only.second);
                        if(Search(h).subset(m,ready,c))return pc(add);
                    }
                    mandatory.push_back(only);
                }
            }
            if (!old) break;
        }
    }
    return 0;
}

struct Example { string code; int target; };
vector<Example> missed[32];
int attempts[32][12]{}, swaps[32][12]{}, extra[32][12]{};
int attached[32]{}, smaller[32]{}, dominating[12]{}, expandedAbove[12]{};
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
        return Search(g).subset(m,ready,c);
    };
    int forcedLeaves=0;
    for (int i = 1; i < d.n; ++i) {
        int p = ix(d.g[i]);
        if (depth[i] < limit || (m & (bit(i) | d.g[i]))) continue;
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
        return Search(h).subset(m,ready,c);
    };
    for(int x=1;x<d.n;x++) {
        if(depth[x]<limit || pc(g[x])!=2 || (m&bit(x)))continue;
        int q=ix(g[x]), y=ix(g[x]^bit(q));
        if(m&(g[y]|bit(y)))continue;
        if(!(m&bit(q)) && pc(g[q])==1+(q!=0))continue;
        int targets=m&bit(q);
        for(int t=m&~bit(q);t&&pc(targets)<3;t&=t-1)
            if(!chord(x,ix(t)))targets|=t&-t;
        if(!targets || pc(targets)>2 || (targets&below(x)))continue;
        int ends=0, maxDepth=limit-2;
        for(int t=m;t;t&=t-1)if(!chord(y,ix(t))){
            ends|=t&-t;
            maxDepth=max(maxDepth,depth[ix(t)]);
        }
        if(ends&below(x))continue;
        int gain=(depth[y]-1-maxDepth)*count[y];
        int cost=depth[ix(targets)]+1-depth[x];
        if(pc(targets)==1){
            if(gain>cost)return true;
            // If y could attach outside, the single exchange would
            // work. With one remaining endpoint its edge is forced.
            if(d.n<=20 && (depth[y]-limit+1)*count[y]>cost && pc(ends)==1) {
                int j=ix(ends);
                for(auto [v,k]:obligations) {
                    auto h=g;
                    link(h,y,j);
                    link(h,v,k);
                    if(Search(h).subset(m,ready,c))return true;
                }
                obligations.push_back({y,j});
            }
            continue;
        }
        if(depth[ix(targets)]!=depth[ix(targets&(targets-1))])continue;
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

// Reopen the next level, trying every forest of at most 'left'
// side vertices and either target value of the new parent.
bool near(Search& d,int goal,int left) {
    int extra[]={0,0,pairCost,pairCost+unit,2*pairCost};
    int c=power(d.n-kp0+left)+lambda(goal)-extra[left];
    if(d.subset(goal,ready,c))return true;
    if(forced(d,goal,left+1,c))return true;
    if(exchange(d,goal,left+1,c,d.n<=20))return true;
    return delayed(d,goal,left+1,c);
}
void reopen(const string& code, int m, int row, int left, int steps) {
    if (steps == 0) {
        cout << "exhausted " << code << " " << m << " " << row << " " << left << endl;
        require(false);
    }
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
            ++expandedAbove[row];
            string tree = t.substr(0,t.size()-1)+code+")";
            int goal = (m << (a+1)) | u;
            Search d(decode(tree));
            if(near(d,goal,left-a))continue;
            reopen(tree,goal,row,left-a,steps-1);
        }
    }
}

// Row 2 handles both one and two side vertices. A successful subset
// in that row suffices for adding a leaf at the next size. Neither an
// exchange nor a maximality argument is inherited by a larger tree.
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

void direct(Search& d, const string& code, int m) {
    if (d.n <= kp0) {
        ++smaller[d.n];
        if (!d.subset(m,ready,pairCost+lambda(m)) && !shortWord(d,m))
            missed[d.n].push_back({code,m});
        return;
    }
    for (int row : {0,2,3,4,5,6,7}) {
        int kp = row == 0 ? kp0 : kp0+1-row;
        ++attempts[d.n][row];
        int c=power(d.n-kp)+lambda(m);
        if (d.subset(m,ready,c)) break;
        if (d.n == 18 && row == 0 && shortWord(d,m)) break;
        if (row == 2) missed[d.n].push_back({code,m});
        if (row < 7 && exchange(d,m,row+1,c)) {
            ++swaps[d.n][row];
            continue;
        }
        ++extra[d.n][row];
        require(row<=4);
        if (forced(d,m,row+1,c)) ++dominating[row];
        else {
            if (row==2) reopen(code,m,row,1,3);
            if (!near(d,m,row)) reopen(code,m,row,row,3);
        }
    }
}

// A removed leaf had an unselected non-leaf as parent. Reinsert it
// as the first child. Orders and repeated presentations are harmless.
void reattach(int n) {
    map<string,vector<int>> list;
    for (const auto& [code,m] : missed[n-1]) {
        int i = 0;
        for (int p = 0; p+1 < int(code.size()); ++p) if (code[p] == '(') {
            ++i;
            if (code[p+1] == ')' || (m & bit(i-1))) continue;
            string tree = code.substr(0,p+1)+"()"+code.substr(p+1);
            int goal = (m & (bit(i)-1)) | bit(i) | ((m & -bit(i)) << 1);
            list[tree].push_back(goal);
        }
    }
    for (auto& [tree,goals] : list) {
        auto g = decode(tree);
        if (n >= kp0+2 && pc(g[0]) == 1) continue;
        Search d(g);
        sort(goals.begin(),goals.end());
        goals.erase(unique(goals.begin(),goals.end()),goals.end());
        for (int m : goals) {
            direct(d,tree,m);
            ++attached[n];
        }
    }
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
        int lo = -1, hi = 51*unit;
        if (d.n >= 12) {
            // Use only selected rows, with a cap on the search.
            hi = (d.n <= 13 ? 80 : 25)*unit;
            if (row < (d.n <= 13 ? 2 : 3) || !test(hi)) {
                worst[d.n][idx] = price[idx] = 100000;
                continue;
            }
        } else if(!test(hi)){require(idx>=6);worst[d.n][idx]=price[idx]=100000;continue;}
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
int partitions = 0;
long long expanded[32]{};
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
    ++expanded[full.size()/2];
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
                (sum[5]%unit!=0 || n>=24 || sum[5]<(n==21?4:n==22?7:11)*unit);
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
void partition(int n, int left, int high, vector<int>& parts, Costs sum) {
    if (left) {
        for (int k = min(left,high); k >= 2; --k) {
            parts.push_back(k);
            partition(n,left-k,k,parts,combine(sum,worst[k]));
            parts.pop_back();
        }
        return;
    }
    ++partitions;
    if (!trouble(n,sum[5],true)) return;
    Lists lists;
    profile(n,parts,lists,initial());
}
void report(int n) {
    cout << n << " " << attached[n] << " " << expanded[n] << " " << missed[n].size();
    for (int row : {0,2,3,4,5,6,7})
        cout << " " << attempts[n][row] << "/" << swaps[n][row] << "/" << extra[n][row];
    cout << endl;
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
        bool yes = Search(h).subset(m, ready, c);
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



// A single extra leaf at any of the 18 internal path vertices.
// All other path targets already meet the budget with the leaf idle.
void checkTwig() {
    verify_order();
    const string path=string(19,'(')+string(19,')');
    Search p(decode(path));
    vector<int> goals;
    p.targets([&](int m) {
        if(!shortWord(p,m) && !p.subset(m,ready,power(2)+lambda(m)))
            goals.push_back(m);
    });
    cout<<"extend "<<goals.size()<<endl;
    for(int h=17;h>=0;--h) {
        const string tree=path.substr(0,h+1)+"()"+path.substr(h+1);
        Search d(decode(tree));
        int tested=0,changed=0;
        for(int target:goals) if(!(target&bit(h))) {
            int m=(target&(bit(h+1)-1)) | bit(h+1) | ((target&-bit(h+1))<<1);
            for(int row:{0,2,3,4,5}) {
                ++tested;
                int c=power(max(1,row)+1)+lambda(m);
                if(d.subset(m,ready,c))break;
                require(later(d,d.g,m,row+1,c,4) || forced(d,m,row+1,c) ||
                        delayed(d,m,row+1,c));
                ++changed;
            }
        }
        cout<<h<<" "<<tested<<" "<<changed<<endl;
    }
}

void checkPath() {
    verify_order();
    const string path=string(19,'(')+string(19,')');
    Search d(decode(path));
    int count=0, shortCount=0;
    int visited[8]{}, changed[8]{};
    d.targets([&](int m) {
        ++count;
        if(shortWord(d,m)) {++shortCount;return;}
        for(int row:{0,2,3,4,5,6,7}) {
            ++visited[row];
            int c=power(max(1,row))+lambda(m);
            if(d.subset(m,ready,c))return;
            if(row==7 || !later(d,d.g,m,row+1,c,4)){
                cerr<<"failed "<<row<<" "<<m<<endl;
                require(false);
            }
            ++changed[row];
        }
    });
    cout<<"path "<<count<<" "<<shortCount<<endl;
    for(int row:{0,2,3,4,5,6,7})cout<<row<<" "<<visited[row]<<" "<<changed[row]<<endl;
    cout<<"depth";
    for(int i=4;i>=0;--i)cout<<" "<<branches[i];
    cout<<endl;
}

} // namespace

// The three runs partition reduced trees by size. All later
// reattachments stay in the run where their reduced tree was checked.
int main(int argc,char** argv) {
    require(argc==2);
    string run=argv[1];
    if(run=="path"){checkPath();return 0;}
    if(run=="twig"){checkTwig();return 0;}
    require(run=="direct" || run=="21" || run=="22-27");
    bool directRun=run=="direct";
    verify_order();
    for (int n = 1; n <= 5; ++n) generate(int(trees.size()),0,n-1,"",true);
    sideTrees.swap(trees);
    require(sideTrees.size()==17);
    for (int n=1; n<=(directRun?20:17); ++n) {
        int first=int(trees.size());
        generate(first,0,n-1,"");
        for (int j=first; j<int(trees.size()); ++j) {
            Graph g=decode(trees[j]);
            if (n>=kp0+2 && pc(g[0])==1) continue;
            Search d(g);
            d.targets([&](int m) {
                if (directRun) direct(d,trees[j],m);
                else small(d,trees[j],m);
            });
        }
        if (directRun) {
            reattach(n);
            if (n<=kp0) cout<<n<<" "<<smaller[n]<<" "<<missed[n].size()<<endl;
            else report(n);
        } else {
            if (n==10) require(worst[n][0]<=46*unit);
            if (n==13) require(worst[n][2]<=80*unit);
            if (n==kp0) cout<<"profiles "<<smallCount<<endl;
        }
    }
    for (int n=21;n<=27;++n) {
        if ((run=="21" && n==21) || (run=="22-27" && n>=22)) {
            vector<int> parts;
            partition(n,n-1,kp0,parts,initial());
            cout<<"trees "<<n<<" "<<todo.size()<<endl;
            if (n>25) require(todo.empty());
            for (const auto& [code,goals] : todo) {
                Search d(decode(code));
                for (int m : goals) direct(d,code,m);
            }
            todo.clear();
        } else if (missed[n-1].empty()) continue;
        reattach(n);
        report(n);
    }
    cout<<"partitions "<<partitions<<endl;
    for (int i : {0,2,3,4})
        cout<<"extra "<<i<<" "<<dominating[i]<<" "<<expandedAbove[i]<<endl;
    if(directRun) for (int n=1;n<=18;++n) {
        cout<<"short "<<n;
        for(int t:singles[n]) cout<<" "<<t;
        cout<<endl;
    }
}
