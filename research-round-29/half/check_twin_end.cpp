// TwinEnd.md. Start at every independent set and undo moves.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <deque>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif

int main() {
    int n, m, boards=0, roots=0, leaves=0, tight=0;
    while (std::cin>>n>>m) {
        assert(2<=n && n<=8);
        ++boards;
        const int all=(1<<n)-1;
        std::array<int,8> near{};
        for (int i=0; i<m; ++i) {
            int u,v;
            std::cin>>u>>v;
            assert(std::cin && 0<=u && u<n && 0<=v && v<n && u!=v);
            near[u]|=1<<v;
            near[v]|=1<<u;
        }
        auto count=[](int s){return std::popcount(unsigned(s));};
        auto id=[](int s){return std::countr_zero(unsigned(s));};
        int alpha=0;
        std::vector<int> terminal;
        std::array<std::vector<int>,256> undo;
        std::array<int,256> f{};
        for (int s=0; s<=all; ++s) {
            bool stable=true;
            for (int t=s; t; t&=t-1) {
                int c=id(t);
                stable&=!(s&near[c]);
                for (int b=near[c]&~s; b; b&=b-1)
                    for (int a=near[id(b)]&~s; a; a&=a-1)
                        undo[s].push_back((s^(1<<c))|(b&-b)|(a&-a));
            }
            if (stable) {
                alpha=std::max(alpha,count(s));
                f[s]=count(s);
                terminal.push_back(s);
            }
        }
        for (int k=1; k<n; ++k) for (int s=1; s<all; ++s)
            if (count(s)==k && f[s]) for (int p:undo[s]) f[p]=std::max(f[p],f[s]);
        for (int y=0; y<n; ++y) {
            ++roots;
            int Y=1<<y, X=near[y];
            bool exceptional=n==2;
            if (count(X)==1) {
                ++leaves;
                if (n==5 && count(near[id(X)])==3) {
                    exceptional=true;
                    for (int i=0; i<n; ++i)
                        if (!((Y|X)>>i&1)) exceptional&=count(near[i])==2;
                }
                int gap=2*std::max(f[all^Y],1+f[all^Y^X])-alpha;
                assert(gap>=1 && (gap==1)==exceptional);
            }

            std::array<int,256> cost;
            cost.fill(999);
            std::deque<int> q;
            for (int s:terminal) { q.push_back(s); cost[s]=0; }
            while (!q.empty()) {
                int s=q.front();
                q.pop_front();
                auto relax=[&](int p,int w) {
                    if (cost[p]>cost[s]+w) {
                        cost[p]=cost[s]+w;
                        if (w) q.push_back(p); else q.push_front(p);
                    }
                };
                for (int p:undo[s]) relax(p,1);
                if (s&Y) relax(s^Y,0); // undo C
                else {
                    relax(s|Y,1); // undo D
                    for (int t=X; t; t&=t-1) relax((s|Y)^(t&-t),1); // undo U or L
                }
            }
            int d=cost[all]+alpha-n;
            assert(2*d+1<=alpha && (2*d+1==alpha)==exceptional);
            if (!exceptional) assert(4218*d+(alpha%2 ? 4012 : 2807)<=1205*n);
            tight+=exceptional;
        }
    }
    std::cout<<"boards "<<boards<<" roots "<<roots<<" leaves "<<leaves<<" equality "<<tight<<"\n";
    assert(boards==12112 && roots==95716 && leaves==5646 && tight==3);
}
