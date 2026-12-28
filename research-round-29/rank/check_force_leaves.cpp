// ForceLeaves.md. Exact paid layers, with free fills and arm permutations.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <unordered_map>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error Enable assertions
#endif

namespace {
using Mask = unsigned;
using Layer = std::unordered_map<Mask, int>;  // maximum D,L count
constexpr Mask bit(int i) { return 1u << i; }

template<int K>
struct Tree {
    // Vertex 0 is the root; 1 is the extra leaf.
    static constexpr int n = 6*K+2;
    std::array<std::vector<int>, n> adj;
    std::vector<Mask> edges;
    std::vector<std::pair<Mask,Mask>> jumps;

    void connect(int a, int b) {
        adj[a].push_back(b);
        adj[b].push_back(a);
        edges.push_back(bit(a)|bit(b));
    }
    Tree() {
        connect(0,1);
        for (int i=2; i<n; i+=6) {
            connect(0,i);
            connect(i,i+1);
            connect(i+1,i+2);
            connect(i+2,i+3);
            connect(i+2,i+4);
            connect(i+3,i+5);
        }
        for (int b=0; b<n; ++b)
            for (int a:adj[b]) for (int c:adj[b])
                if (a!=c) jumps.emplace_back(bit(a)|bit(b),bit(c));
    }

    static Mask canonical(Mask s) {
        std::array<Mask,K> arms;
        for (int i=0; i<K; ++i) arms[i]=(s>>(2+6*i))&63u;
        std::sort(arms.begin(),arms.end());
        s &= 3u;
        for (int i=0; i<K; ++i) s |= arms[i]<<(2+6*i);
        return s;
    }
    static void record(Layer& level, Mask s, int j) {
        auto& best = level[canonical(s)];
        best=std::max(best,j);
    }
    bool stable(Mask s) const {
        for (Mask e:edges) if ((s&e)==e) return false;
        return true;
    }

    void verify() const {
        Layer level{{bit(n)-1,0}};
        for (int h=0; h<=3*K; ++h) {
            // No two consecutive free moves are possible.
            Layer closed=level;
            for (auto [s,j]:level) if (!(s&1u)) record(closed,s|1u,j);

            int empty=-1, full=-1;
            for (auto [s,j]:closed) if (stable(s)) {
                auto& best = (s&1u) ? full : empty;
                best=std::max(best,j);
            }
            if (h==3*K) {
                std::cout<<"arms "<<K<<" order "<<n<<" cost "<<h
                         <<" vacant "<<empty<<" occupied "<<full<<"\n";
                assert(empty==-1 && full==K-1);
                return;
            }
            assert(empty==-1 && full==-1);
            level.clear();
            for (auto [s,j]:closed) {
                if (s&1u) {
                    record(level,s^1u,j+1);  // D
                    for (int u:adj[0])      // U if occupied, L if empty
                        record(level,s^1u^bit(u),j+!(s&bit(u)));
                }
                for (auto [ab,c]:jumps)
                    if ((s&(ab|c))==ab) record(level,s^ab^c,j);
            }
        }
    }
};
}  // namespace

int main() {
    Tree<3>().verify();
    Tree<4>().verify();
}
