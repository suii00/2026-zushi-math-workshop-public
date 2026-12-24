// Each new increasing path ending across the current edge extends an older path.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using Edge = std::pair<int,int>;
int conflicts(int n, const std::vector<Edge>& edges, const std::vector<int>& order) {
    uint64_t reached[64];
    for(int i=0;i<n;++i) reached[i]=uint64_t(1)<<i;
    int score=0;
    for(int i:order) {
        auto [u,v]=edges[i];
        score+=__builtin_popcountll(reached[u]&reached[v]);
        reached[u]=reached[v]=reached[u]|reached[v];
    }
    return score;
}
int main(){
    int n,m;
    if(!(std::cin>>n>>m) || n<1 || n>64) return 1;
    std::vector<Edge> edges(m);
    for(auto& [u,v]:edges) if(!(std::cin>>u>>v) || u<0 || u>=n || v<0 || v>=n) return 1;
    std::mt19937 rng(614);
    std::vector<int> order(m);
    std::iota(order.begin(),order.end(),0);
    for(int restart=0;restart<100;++restart) {
        std::shuffle(order.begin(),order.end(),rng);
        int cost=conflicts(n,edges,order);
        for(int t=0;t<300000 && cost>0;++t) {
            int i=rng()%m, j=rng()%m;
            std::swap(order[i],order[j]);
            int next=conflicts(n,edges,order);
            if(next<=cost || (next==cost+1 && rng()%20==0)) cost=next;
            else std::swap(order[i],order[j]);
        }
        if(cost==0) {
            for(int i=0;i<m;++i) std::cout<<order[i]<<(i+1==m?'\n':' ');
            return 0;
        }
    }
    return 2;
}
