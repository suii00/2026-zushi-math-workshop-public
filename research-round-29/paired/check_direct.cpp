// Raw occupancy moves. No graph library or stored profile is used.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error Keep assertions enabled
#endif

namespace {
struct Move {
    int src, dst, a, b;
};
struct Totals {
    int boards = 0, roots = 0, arcs = 0, rigidity = 0, prices = 0, price_equal = 0;
} total;

void check(int n, int graph) {
    int full = (1<<n)-1;
    std::array<int,6> N{};
    for (int v=0; v<n; ++v) for (int u=0; u<v; ++u, graph>>=1) if (graph&1) {
        N[v] |= 1<<u;
        N[u] |= 1<<v;
    }
    int seen = 1;
    for (int i=0; i<n; ++i) for (int v=0; v<n; ++v) if (seen>>v&1) seen |= N[v];
    if (seen != full) return;
    ++total.boards;
    auto bit = [](int s){return std::countr_zero(unsigned(s));};
    auto size = [](int s){return std::popcount(unsigned(s));};
    std::vector<Move> jumps;
    for (int mid=0; mid<n; ++mid)
        for (int a=N[mid]; a; a&=a-1) for (int c=N[mid]^(a&-a); c; c&=c-1)
            jumps.push_back({(a&-a)|(1<<mid),c&-c,1,1});
    int alpha = 0, freeScore = 0;
    std::array<int,64> f{}, nu{};
    std::vector<int> stable;
    for (int k=0; k<=n; ++k) for (int s=0; s<=full; ++s) if (size(s)==k) {
        if (s) {
            int v=bit(s), rest=s^(1<<v);
            nu[s] = nu[rest];
            for (int t=rest&N[v]; t; t&=t-1)
                nu[s] = std::max(nu[s],1+nu[rest^(t&-t)]);
        }
        if (!nu[s]) {alpha=k; stable.push_back(s);}
        f[s]=-1;
        for (auto e:jumps) if ((s&(e.src|e.dst))==e.src)
            f[s]=std::max(f[s],f[s^e.src^e.dst]);
        if (f[s]<0) { f[s]=k; assert(!nu[s] || s==full); }
        if (k==n-1) freeScore=std::max(freeScore,f[s]);
    }
    assert(2*freeScore >= alpha);
    int tau=n-alpha;
    for (int v=0; v<n; ++v) {
        ++total.roots;
        int x=1<<v, X=f[full^x];
        auto moves=jumps;
        moves.push_back({x,0,0,2});
        moves.push_back({0,x,0,0});
        for (int nb=N[v]; nb; nb&=nb-1) {
            int y=nb&-nb;
            moves.push_back({x|y,0,2,0});
            moves.push_back({x,y,0,2});
        }
        // In integer units of one half. Nonnegative costs e*A+t*B.
        // Add (2-e-t)*c only at the terminal state.
        std::array<std::vector<std::pair<int,int>>,64> next;
        for (int s=0; s<=full; ++s)
            for (auto z:moves) if ((s&(z.src|z.dst))==z.src)
                next[s].push_back({s^z.src^z.dst,3*z.a+z.b});
        for (auto [e,t]:{std::pair{1,1},{0,0},{2,0},{0,2},{1,3},{3,2},{8,1}}) {
            std::array<int,64> dist;
            dist.fill(100000);
            dist[full]=0;
            // Repeated relaxation also covers zero-cost edges.
            for (int run=0; ; ++run) {
                bool progress=false;
                for (int s=full; s>=0; --s) for (auto [q,w]:next[s]) {
                    int u=dist[s]+e*(w/3)+t*(w%3);
                    if (u<dist[q]) { dist[q]=u; progress=true; }
                }
                if (!progress) break;
                assert(run<full);
            }
            int z=100000;
            for (int s:stable) z=std::min(z,dist[s]+(2-e-t)*(n-size(s))-2*tau);
            assert(2*z+2*t+std::abs(e-t)<=2*alpha);
            assert(z<=2*(alpha/2));
            ++total.prices;
            total.price_equal += (2*z+2*t+std::abs(e-t)==2*alpha);
            if (e!=1 || t!=1) continue;
            assert(z%2==0);
            int d=z/2, m=d+tau, j=1204*tau-1806*d-(2*nu[full]-tau)-397;
            assert(j>=0 && nu[full]>=d && 2*d+1<=alpha);
            if (2*d+1==alpha) ++total.rigidity;
            for (int nb=N[v]; nb; nb&=nb-1) {
                int y=nb&-nb, Y=f[full^x^y], Z=f[full^y];
                ++total.arcs;
                int g=X+Y-alpha, h=std::abs(X-Y-1), u=n-m-std::max(X,Y+1);
                assert(g>=0 && Z+Y>=alpha && u>=0 && Z<=n-m);
                assert(1205*n-4218*d-1602==1205*(g+h+2*u)+2*(nu[full]-d)+j);
                if (2*d+1==alpha) assert(X==Z && X==Y+1 && X+Y==alpha);
            }
        }
    }
}
}

int main() {
    for (int n=2; n<=6; ++n) for (int g=0; g<(1<<(n*(n-1)/2)); ++g) check(n,g);
    std::cout << "graphs " << total.boards << " roots " << total.roots << " arcs "
              << total.arcs << " rigidity " << total.rigidity << " prices "
              << total.prices << " price equality " << total.price_equal << '\n';
}
