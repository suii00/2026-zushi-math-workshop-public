// C++17. Independent reverse search for the sharper twelve-vertex
// threshold. Generate rooted trees as non-increasing sibling subtrees
// in preorder. No input from a forward search is used.
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <string>
#include <stdexcept>
#include <vector>

namespace {
constexpr int n = 12, full = (1 << n)-1;
constexpr int bit(int i) { return 1 << i; }
using Graph = std::array<int,n>;

void verify(bool ok) {
    if (!ok) throw std::runtime_error("failed check");
}
void add(Graph& g,int u,int v) {
    g[u] |= bit(v);
    g[v] |= bit(u);
}
Graph family(int arms) {
    Graph g{};
    int d = n-1-2*arms;
    for (int v=1;v<=d;++v) add(g,v-1,v);
    for (int i=d+1;i<n;i+=2) {
        add(g,d,i);
        add(g,i,i+1);
    }
    return g;
}

int count(int s) {
    int answer = 0;
    for (;s;s &= s-1) ++answer;
    return answer;
}
bool independent(const Graph& g,int s) {
    for (int x=0;x<n;x++) if ((s & bit(x)) && (s & g[x])) return false;
    return true;
}

// Compare (p-5-root)*phi + (q-4+root) with 0 by squaring only
// when the signs of the rational and irrational terms are opposite.
bool within(int p,int q,int root) {
    int b = p-5-root, a = 2*(q-4+root)+b;
    if (b>0) return a<0 && a*a >= 5*b*b;
    if (b<0) return a<=0 || a*a <= 5*b*b;
    return a<=0;
}

enum Head { none, firstE, firstF, firstS, goodF, goodS };
struct Node { int s,p,q; Head h; };
std::array<int,1<<n> lowIndex;

// The path from this node to the target starts with the recorded head.
// A new letter is prepended, so E and R terminate any valid pair.
bool reachable(const Graph& g,int target) {
    int root = target&1;
    // For p>=8 the price is at least 8*phi > phi^5 + phi.
    std::array<unsigned char,(1<<n)*8*6> least;
    least.fill(255);
    std::vector<Node> todo;
    auto put = [&](int s,int p,int q,Head h) {
        if (!within(p,q,root)) return;
        verify(p<8 && q<=12);
        int k = (s*8+p)*6+h;
        if (least[k] <= q) return;
        least[k] = static_cast<unsigned char>(q);
        todo.push_back({s,p,q,h});
    };
    put(target,0,0,none);
    while (!todo.empty()) {
        auto [s,p,q,h] = todo.back();
        todo.pop_back();
        if (s==full) return true;
        if ((h==goodF || h==goodS) && count(s)==n-1) return true;
        if (s & 1) {
            // Reverse F. The accepted pairs are FF, FS, FE, SF.
            put(s-1,p+1,q,h==none ? firstF : goodF);
        } else {
            put(s+1,p+1,q,firstE);
            for (int a=g[0];a;a&=a-1) {
                int y = a & -a;
                if (s & y) put(s+1-y,p,q+1,h==firstF || h==goodF ? goodS : firstS);
                else put(s+1+y,p,q+1,none);
            }
        }
        // Reverse an internal jump over an empty middle vertex.
        for (int a=full^s;a;a&=a-1) {
            int b = lowIndex[a];
            for (int from=g[b]&~s;from;from&=from-1)
                for (int to=g[b]&s;to;to&=to-1)
                    put(s+bit(b)+(from&-from)-(to&-to),p,q,h);
        }
    }
    return false;
}

struct Counts { int checked=0,missed=0,chords=0,exchanges=0; };
std::array<Counts,4> totals;

void test(const Graph& g) {
    int arms=1; // 1 labels all remaining trees.
    for(int r:{0,2,3}) if(g==family(r)) arms=r;
    int leaves=0;
    for (int i=1;i<n;i++) if(count(g[i])==1) leaves|=bit(i);
    auto& [checked,missed,chords,exchanges]=totals[arms];
    constexpr int odd = 0xaaa;
    for(int t=0;t<=full;t++){
        if ((t&leaves)!=leaves || !independent(g,t)) continue;
        ++checked;
        if (reachable(g,t)) continue;
        verify(arms!=1);
        ++missed;
        if (arms==0) verify(count(t)<=6 && independent(g,odd) && reachable(g,odd));
        if (arms==3) verify(t==odd || t==(odd-2+1));
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
            if ((g[i]&bit(j)) || ((t&bit(i)) && (t&bit(j)))) continue;
            Graph h=g;
            add(h,i,j);
            ++chords;
            if (reachable(h,t)) continue;
            verify(arms==0 && i==8 && j==11 && (t>>8)==10);
            int alt=t-bit(9)-bit(11)+bit(8)+bit(10);
            verify(independent(h,alt) && reachable(h,alt));
            ++exchanges;
        }
    }
}

// Count rooted unordered trees independently by multiplying the factors
// (1-X^i)^(-T_i), truncated before degree n.
int expected_trees() {
    std::array<int,n> coeff{};
    coeff[0]=1;
    for (int i=1;i<n;++i) {
        int multiplicity=coeff[i-1];
        for (int j=0;j<multiplicity;++j)
            for (int k=i;k<n;++k) coeff[k]+=coeff[k-i];
    }
    return coeff[n-1];
}

std::string canonical(const Graph& g,int x,int parent) {
    std::vector<std::string> subtrees;
    for (int y=0;y<n;++y) if(y!=parent && (g[x]&bit(y)))
        subtrees.push_back(canonical(g,y,x));
    std::sort(subtrees.begin(),subtrees.end());
    std::string code="(";
    for(const auto& sub:subtrees) code+=sub;
    return code+")";
}

// Replace the last level above one by its parent's level and repeat
// the intervening subtree, truncating the last copy if necessary.
bool next_tree(std::array<int,n>& level) {
    int k=n-1;
    while (k>0 && level[k]==1) --k;
    if (k==0) return false;
    int p=k-1;
    while (p>=0 && level[p]!=level[k]-1) --p;
    verify(p>=0);
    for(int i=k;i<n;++i) level[i]=level[i-(k-p)];
    return true;
}

// Vertices 0,1,...,6 are the center and three arms (1,2),(3,4),(5,6).
// Vertices 7,8 are the first two vertices of the long path.
void local_checks() {
    Graph g{};
    for (int i:{1,3,5}) {
        add(g,0,i);
        add(g,i,i+1);
    }
    add(g,0,7);
    add(g,7,8);
    constexpr int head=bit(7)-1, nine=bit(9)-1;
    int transitions=0;
    for (int Y:{0,1}) {
        constexpr int Z=1;
        int z=Z+Y;
        auto inner=[=](int s) {
            std::array<int,4> w{0,Y,z+Y,z};
            int charge=(s&1)*z;
            for(int i:{1,3,5}) charge+=w[(s>>i)&3];
            return charge;
        };
        auto total=[=](int s) {
            return inner(s)+Z*((s>>7)&1)+Y*((s>>8)&1);
        };
        int bound=4*z-Z;
        for(int i:{0,2,4,6}) verify(inner(head-bit(i))<=bound);
        for(int b=0;b<9;b++) for(int a=0;a<9;a++) for(int c=0;c<9;c++) {
            if (a==c || !(g[b]&bit(a)) || !(g[b]&bit(c))) continue;
            for(int s=0;s<=nine;s++) if ((s&bit(a)) && (s&bit(b)) && !(s&bit(c))) {
                int t=s-bit(a)-bit(b)+bit(c);
                ++transitions;
                verify(total(t)<=total(s));
                if((s&head)==head || (count(s)==8 && (c==1 || c==3 || c==5))) verify(inner(t)<=bound);
            }
        }
    }
    int state=nine-bit(1);
    auto jump=[&](int a,int b,int c) {
        verify(a!=c && (g[b]&bit(a)) && (g[b]&bit(c)));
        verify((state&bit(a)) && (state&bit(b)) && !(state&bit(c)));
        state=state-bit(a)-bit(b)+bit(c);
    };
    jump(3,0,1);
    for (int a:{1,5,0}){
        jump(8,7,0);
        if(a) jump(a,0,7);
        verify(!(state&bit(8)));
        state+=bit(8);
    }
    verify(state==bit(0)+bit(2)+bit(4)+bit(6)+bit(8));
    std::cout<<"local inequalities "<<transitions<<" initial word FFF\n";
}
} // namespace

int main(){
    local_checks();
    for (int i=2;i<=full;i+=2) lowIndex[i]=lowIndex[i/2]+1;
    int trees=0,targets=0;
    std::set<std::string> seen;
    std::array<int,n> level;
    for(int i=0;i<n;++i) level[i]=i;
    do {
        Graph g{};
        for(int i=1;i<n;++i){
            int j=i-1;
            while(j>=0 && level[j]!=level[i]-1) --j;
            verify(j>=0);
            add(g,i,j);
        }
        verify(seen.insert(canonical(g,0,-1)).second);
        test(g);
        ++trees;
    } while(next_tree(level));
    for(int arm:{0,1,2,3}){
        const auto [checked,missed,chords,exchanges]=totals[arm];
        verify(missed==std::array<int,4>{10,0,5,2}[arm] && exchanges==(arm==0?5:0));
        targets+=checked;
        if(arm==1) std::cout<<"other ";
        else std::cout<<"arms "<<arm<<" ";
        std::cout<<"tested "<<checked<<" residual "<<missed
                 <<" chords "<<chords<<" exchanges "<<exchanges<<'\n';
    }
    verify(trees==expected_trees() && trees==4766 && targets==34821);
    std::cout<<"trees "<<trees<<" targets "<<targets<<'\n';
}
