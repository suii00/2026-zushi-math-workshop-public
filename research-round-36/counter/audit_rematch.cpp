// Exhaustive small comparison for the additional matching certificate.
// The inactive white vertices have no neighbours and are always empty.
#define REMATCH
#include "interval.hpp"

int main() {
    using namespace interval;
    build_rules();
    Count settings=0, tests=0, wins=0;
    constexpr Mask hWhite=bit(3)|bit(4), blackH=bit(5)|bit(6)|bit(7)|bit(8);
    constexpr Mask white=full&~(bit(2)|blackH), t=white&~hWhite;
    // Each H-black vertex has one of the three nonempty white-neighbour sets.
    for(int pattern=0;pattern<81;++pattern) {
        Adj g{};
        edge(g,0,2); edge(g,1,2);
        int rest=pattern;
        for(int i=5;i<9;++i) {
            int options=rest%3+1;
            rest/=3;
            for(int j=0;j<2;++j) if(options&(1<<j)) edge(g,i,j+3);
        }
        vector<pair<int,int>> all;
        for(int i=5;i<9;++i) for(int j=5;j<9;++j)
            if(i!=j && (g[i]&bit(3)) && (g[j]&bit(4))) all.emplace_back(i,j);
        for(auto [i,j]:all) for(int choices=0;choices<4;++choices) {
            Mask x=((choices&1)?bit(i):0)|((choices&2)?bit(j):0);
            if(((x&bit(i)) && g[i]!=bit(3)) || ((x&bit(j)) && g[j]!=bit(4))) continue;
            Adj pairs{};
            edge(pairs,2,0); edge(pairs,i,3); edge(pairs,j,4);
            Stats stats;
            Graph test(g,pairs,white,x,stats);
            test.restrictEdges(bit(2),t);
            test.g=g;
            add_count(settings);
            for(Mask p=0;p<bit(9);++p) {
                // Independently try both mates of S and each ordered
                // injection of H's two white vertices into its four black ones.
                auto conflict=[&](int a,int b) { return (p&bit(a)) && (p&bit(b)); };
                int best=-100;
                for(int a:{0,1}) for(auto [b,c]:all) {
                    if(conflict(2,a) || conflict(b,3) || conflict(c,4)) continue;
                    Mask paired=bit(b)|bit(c);
                    int gain=popcount(p&(white|(paired&x)))-popcount(p&blackH&~paired);
                    best=max(best,gain);
                }
                int hit=popcount(p&(white|x));
                for(int need=0;need<=hit;++need) {
                    bool found=test.rematch(p,need,hit);
                    assert(found==(best>=need));
                    add_count(tests);
                    if(found) add_count(wins);
                }
            }
        }
    }
    cout<<"settings "<<settings<<" tests "<<tests<<" sufficient "<<wins<<" verified\n";
}
