#include <array>
#include <iostream>
#include <utility>
#include <vector>

// At a conflict the only admissible branch is to skip the call. The remaining
// depth is bounded by the allowed number of omissions, here three.
using Calls = std::vector<std::pair<int,int>>;
bool search(const Calls& edges, int index, int omissions,
            std::array<unsigned,30>& sources, std::vector<int>& skipped) {
    if (index == static_cast<int>(edges.size())) return omissions == 3;
    auto [u,v] = edges[index];
    unsigned a = sources[u], b = sources[v];
    if ((a & b) == 0) {
        sources[u] = sources[v] = a | b;
        if (search(edges,index+1,omissions,sources,skipped)) return true;
        sources[u] = a; sources[v] = b;
    }
    if (omissions == 3) return false;
    skipped.push_back(index);
    if (search(edges,index+1,omissions+1,sources,skipped)) return true;
    skipped.pop_back();
    return false;
}

int main() {
    int schedules = 0;
    for (int s=2; s<15; ++s) for (int t=2; t<15; ++t) for (int u=2; u<15; ++u) {
        if (s==t || s==u || t==u) continue;
        Calls edges;
        for (int shift : {0,1,s,t,u})
            for (int v=0; v<15; ++v) edges.emplace_back(v,15+(v+shift)%15);
        std::array<unsigned,30> sources;
        for (int v=0; v<30; ++v) sources[v] = 1u<<v;
        std::vector<int> skipped;
        if (search(edges,0,0,sources,skipped)) {
            std::cout << "72 edges, shifts 0 1 " << s << ' ' << t << ' ' << u << ", omissions";
            for (int i : skipped) std::cout << ' ' << i;
            std::cout << '\n'; return 0;
        }
        ++schedules;
    }
    std::cout << "no 72-edge construction among " << schedules << " five-round matching orders (shifts 0,1,s,t,u) after three omissions\n";
}
