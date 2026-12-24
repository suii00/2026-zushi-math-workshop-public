// Find unrestricted edge orders. joins14.py verifies each by a separate algorithm.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using Edge = std::pair<int,int>;

int collisions(const std::vector<Edge>& edges, const std::vector<int>& order) {
    std::array<unsigned,23> sources;
    for(int v=0;v<23;++v) sources[v]=1u<<v;
    int score=0;
    for(int i: order) {
        auto [u,v]=edges[i];
        score+=__builtin_popcount(sources[u]&sources[v]);
        unsigned merged=sources[u]|sources[v];
        sources[u]=sources[v]=merged;
    }
    return score;
}

int main() {
    std::mt19937 rng(1404);
    std::array<int,6> key;
    while(std::cin>>key[0]) {
        for(int i=1;i<6;++i) std::cin>>key[i];
        int m; std::cin>>m;
        std::vector<Edge> edges(m);
        for(auto& [u,v]:edges) std::cin>>u>>v;
        std::vector<int> order(m);
        std::iota(order.begin(),order.end(),0);
        bool found=false;
        for(int restart=0;restart<100 && !found;++restart) {
            std::shuffle(order.begin(),order.end(),rng);
            int cost=collisions(edges,order);
            for(int t=0;t<50000 && cost>0;++t) {
                int i=rng()%m, j=rng()%m;
                std::swap(order[i],order[j]);
                int trial=collisions(edges,order);
                if(trial<=cost || (trial==cost+1 && rng()%13==0)) cost=trial;
                else std::swap(order[i],order[j]);
            }
            found=cost==0;
        }
        if(!found) return 2;
        for(int k:key) std::cout<<k<<' ';
        for(int i=0;i<m;++i) std::cout<<order[i]<<(i+1==m?'\n':' ');
    }
}
