// Connected labelled boards of orders 2 through 6.
// Score optimised over all reachable partial plays in a spanning cut,
// terminal count computed independently using all edges of the board.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;

namespace {
constexpr int B = 64;
int pc(int a) { return popcount(unsigned(a)); }
void require(bool ok) {
    if (!ok) throw logic_error("failed comparison");
}
struct Board {
    int n, full;
    array<int,6> adj{};
    array<int,B> matching{}, terminal{}, alpha{};
    array<int,B> holes{};
    vector<pair<int,int>> jumps;
    explicit Board(int n) : n(n), full((1<<n)-1) {}
    void add(int i, int j) {
        adj[i] |= 1<<j;
        adj[j] |= 1<<i;
    }
    bool connected() const {
        int component = 1;
        for (int r=0; r<n; ++r)
            for (int i=0; i<n; ++i) if ((component>>i)&1)
                component |= adj[i];
        return component == full;
    }
    void tabulate() {
        for (int j=0; j<n; ++j)
            for (int x=adj[j]; x; x&=x-1)
                for (int y=adj[j]^(x&-x); y; y&=y-1)
                    jumps.emplace_back((1<<j)|(x&-x), y&-y);
        for (int s=1; s<=full; ++s) {
            int i=countr_zero(unsigned(s)), t=s^(1<<i);
            alpha[s] = max(alpha[t], 1+alpha[t & ~adj[i]]);
            matching[s] = matching[t];
            for (int e=t & adj[i]; e; e&=e-1)
                matching[s] = max(matching[s], 1+matching[t^(e&-e)]);
        }
    }
    int solve() {
        int best=0;
        // Smaller cardinalities first, since every jump consumes one peg.
        for (int k=1; k<n; ++k)
            for (int s=1; s<full; ++s) if (pc(s)==k) {
                for (auto [ab,c] : jumps)
                    if ((s & (ab|c)) == ab)
                        terminal[s] = max(terminal[s],terminal[s^ab^c]);
                if (!terminal[s]) terminal[s]=k;
                if (k==n-1) best=max(best,terminal[s]);
            }
        return best;
    }
    void explore() {
        for (int k=n-1; k>0; --k)
            for (int s=1; s<full; ++s) if (pc(s)==k && (k==n-1 || holes[s])) {
                if (k==n-1) holes[s]=full^s;
                for (auto [ab,c] : jumps)
                    if ((s & (ab|c)) == ab)
                        holes[s^ab^c]|=holes[s];
            }
    }
    int score(int a, int starts) const {
        int b=full^a, result=-n;
        for (int s=1; s<full; ++s) if (holes[s]&starts) {
            int p=s&a, w=s&b;
            result=max(result,pc(p)-pc(w)+matching[(a^p)|w]);
        }
        return result;
    }
};
}

int main() {
    for (int n=2; n<=6; ++n) {
        int graphs=0, cuts=0, trials=0, nonbipartite=0;
        int starts=0, deficit=0;
        for (int code=0; code<1<<(n*(n-1)/2); ++code) {
            Board g(n);
            int offset=0;
            for (int i=0; i<n; ++i) for (int j=0; j<i; ++j)
                if ((code >> offset++) & 1) g.add(i,j);
            if (!g.connected()) continue;
            ++graphs;
            g.tabulate();
            int full=g.full, f=g.solve(), alpha=g.alpha[full];
            int odd=n, covered=n, covered_max=n;
            // Compute minimum odd cycle transversal independently by splitting
            // every induced subgraph into two independent sets.
            for (int x=0; x<=full; ++x) if (pc(x)==g.alpha[x]) {
                int y=g.alpha[full^x];
                odd=min(odd,n-pc(x)-y);
            }
            for (int a=1; a<full; a+=2) {
                int b=full^a;
                Board h(n);
                for (int i=0; i<n; ++i) if (a&(1<<i))
                    for (int j=0; j<n; ++j) if (g.adj[i] & b & (1<<j)) h.add(i,j);
                if (!h.connected()) continue;
                ++cuts;
                h.tabulate();
                h.explore();
                int mu=h.matching[full], u=h.score(a,full), v=h.score(b,full);
                require(3*(u-pc(a)+pc(b))>=mu && 3*(v-pc(b)+pc(a))>=mu);
                int tax=pc(a)-g.alpha[a], fee=pc(b)-g.alpha[b];
                require(u<=f+3*tax+fee && v<=f+3*fee+tax);
                covered=min(covered,tax+fee);
                if (mu==g.matching[full]) covered_max=min(covered_max,tax+fee);
                int best=-2*n;
                for (int bit=1; bit<=full; bit*=2) {
                    int i=h.score(a,bit), j=h.score(b,bit), fixed=g.terminal[full^bit];
                    best=max(best,i+j);
                    require(i<=fixed+3*tax+fee && j<=fixed+3*fee+tax);
                    require(i+j+1>=mu);
                    require(2*fixed+1+4*(tax+fee)>=mu);
                    require(3*fixed+1+5*(tax+fee)>=alpha);
                    if (i+j<mu) ++deficit;
                    ++starts;
                }
                require(best>=mu && 2*f+4*(tax+fee)>=mu);
                require(3*f+5*(tax+fee)>=alpha+1);
                for (int x=0; x<=full; ++x) {
                    int l=a&~x, r=b&~x;
                    if (pc(l)!=g.alpha[l] || pc(r)!=g.alpha[r]) continue;
                    ++trials;
                    int rhs=alpha+1+3*abs(pc(l)-pc(r))-7*pc(x);
                    require(4*f>=rhs);
                }
            }
            if (odd>0) ++nonbipartite;
            require(covered==odd && covered_max==odd && 4*f+7*odd>=alpha+1);
            require(2*f+4*odd>=g.matching[full] && 3*f+5*odd>=alpha+1);
        }
        cout << n << " " << graphs << " " << cuts << " " << trials
             << " " << nonbipartite << " " << starts << " " << deficit << "\n";
    }
}
