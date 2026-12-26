// Independent exhaustive checks for the extra deletions in SquareTerm.
// C++20. All one-hole starts, all legal jumps, all nonbridge deletions.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error "Keep assertions enabled"
#endif

using Edge = std::pair<int,int>;
using Edges = std::set<Edge>;
constexpr int o=0, a=1, b=2, t=7, v=8, u=9, q=10;
constexpr Edge e{b,t}, f{o,t}, vu{v,u}, vq{v,q};
constexpr int N=18;
using Mask = unsigned;
constexpr Mask bit(int i) {return Mask(1)<<i;}
constexpr Mask all=bit(N)-1, arm=bit(a)|bit(b);

Edges board(int kind) {
    // Independent triple 11..13, clique 14..17 except as specified.
    Edges E{{o,a},{a,b},e,f,{o,3},{3,4},{o,5},{5,6},{t,v},vu,vq};
    for (int i=11;i<=13;i++) {
        E.insert({u,i}); E.insert({q,i});
        for (int j=14;j<=17;j++) E.insert({i,j});
    }
    for (int i=14;i<=17;i++)
        for (int j=i+1;j<=17;j++) E.insert({i,j});
    if (kind==0 || kind==1) {
        E.insert({u,q});
        if (kind==1) E.insert({q,14});
    } else {
        E.erase({14,15});
        E.insert({u,14}); E.insert({q,15});
        E.erase({11,14});
    }
    return E;
}

struct Result {int F, alpha;};
std::uint64_t states=0, jumps=0, runs=0;

Result solve(const Edges &E, Mask vertices) {
    Mask adj[N]{};
    for (auto [x,y]:E) {
        assert(0<=x && x<y && y<N);
        if ((vertices&bit(x)) && (vertices&bit(y))) {
            adj[x]|=bit(y); adj[y]|=bit(x);
        }
    }
    Mask component=bit(o);
    for (int i=0;i<N;i++)
        for (int j=0;j<N;j++)
            if (component&bit(j)) component|=adj[j];
    if (component!=vertices) return {-1,-1};
    // Flags for reachability, and for all independent sets in a separate DP.
    std::vector<unsigned char> reachable(all+1), independent(all+1);
    for (int j=0;j<N;j++)
        if (vertices&bit(j)) reachable[vertices^bit(j)]=1;
    independent[0]=1;
    int alpha=0;
    for (Mask s=1;s<=vertices;s++) {
        if (s & ~vertices) continue;
        int j=std::countr_zero(s);
        independent[s]=independent[s^bit(j)] && !(s&adj[j]);
        if (independent[s]) alpha=std::max(alpha,std::popcount(s));
    }
    // A jump reduces the peg count, not necessarily the numerical mask.
    // Process layers from high to low peg count.
    int best=0;
    for (int r=std::popcount(vertices)-1;r>0;r--) {
        for (Mask s=vertices;s;s=(s-1)&vertices) {
            if (!reachable[s] || std::popcount(s)!=r) continue;
            states++;
            bool terminal=true;
            for (Mask mid=s;mid;mid&=mid-1) {
                int j=std::countr_zero(mid);
                for (Mask from=adj[j]&s;from;from&=from-1)
                    for (Mask to=adj[j]&~s;to;to&=to-1) {
                        Mask next=s^bit(j)^bit(std::countr_zero(from))^bit(std::countr_zero(to));
                        reachable[next]=1;
                        terminal=false;
                        jumps++;
                    }
            }
            assert(terminal==bool(independent[s]));
            if (terminal) best=std::max(best,r);
        }
    }
    runs++;
    return {best,alpha};
}

// Degrees distinguish the two choices in case 2 even without labels.
void shapes(const Edges &E, int k) {
    std::array<int,N> degree{};
    for (auto [i,j]:E) {degree[i]++;degree[j]++;}
    for (int i=0;i<N;i++) assert((degree[i]<5)==(i<=v));
    auto signature=[&](int w) {
        std::multiset<int> result;
        for (auto [i,j]:E) {
            if (i==w) result.insert(degree[j]);
            if (j==w) result.insert(degree[i]);
        }
        return result;
    };
    if (k==0) {
        auto swap=[](int w) {return w==q ? u : (w==u ? q : w);};
        for (auto [i,j]:E)
            assert(E.count(std::minmax(swap(i),swap(j))));
    }
    if (k==1) assert(degree[q]==degree[u]+1);
    if (k==2) {
        assert(degree[q]==5 && degree[u]==5);
        assert(signature(u)==std::multiset<int>({3,5,5,6,6}));
        assert(signature(q)==std::multiset<int>({3,5,6,6,6}));
    }
}

Edges check(const Edges &E, Mask vertices, int F) {
    auto G=solve(E,vertices);
    assert(G.F==F && G.alpha==F);
    Edges bridges,losses;
    for (auto cut:E) {
        if (!(vertices&bit(cut.first)) || !(vertices&bit(cut.second))) continue;
        auto R=E;
        R.erase(cut);
        auto Y=solve(R,vertices);
        if (Y.F<0) {
            bridges.insert(cut);
            continue;
        }
        if (Y.F<F) {
            losses.insert(cut);
            assert(Y.F==F-1 && Y.alpha==F);
        } else {
            assert(Y.F==F);
        }
    }
    Edges expected{{o,3},{3,4},{o,5},{5,6},{t,v}};
    if (vertices!=all) expected.insert(f);
    assert(bridges==expected);
    return losses;
}

int main() {
    for (int k=0;k<3;k++) {
        auto E=board(k);
        shapes(E,k);
        auto losses=check(E,all,8);
        auto small=check(E,all^arm,7);
        Edges expected{vq};
        if (k!=1) expected.insert(vu);
        assert(small==expected);
        expected.insert(e);
        expected.insert(f);
        assert(losses==expected);
        std::cout<<"case "<<k<<" losses "<<losses.size()<<" smaller "<<small.size()<<"\n";
    }
    std::cout<<"runs "<<runs<<" states "<<states<<" jumps "<<jumps<<"\n";
}
