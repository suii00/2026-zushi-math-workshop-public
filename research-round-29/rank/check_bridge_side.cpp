// BridgeSide.md. Only the one-sided bounds for trees are needed.
#include "../../lean/edge-loss/rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "../../lean/edge-loss/check_cactus_ears.cpp"

int main(int argc,char **argv) {
    assert(argc==2);
    build_rules();
    Family cactus,trees;
    ifstream in(string(argv[1])+"/three.rows");
    int rank,w,n,m;
    assert(in>>rank>>w>>n>>m);
    assert(rank==3 && w==W && n==N && m==missing);
    rank_three::read(in,cactus,487);
    rank_three::read(in,trees,222);
    assert(covers(trees,leaf()));
    long products=0;
    for (const auto &a:trees) for (const auto &b:trees) {
        assert(covers(trees,merge_at_root(a,b)));
        ++products;
    }
    cout<<"trees "<<trees.size()<<" products "<<products<<endl;

    for (int t:{0,1}) {
        int count=0,negative=0,bridge=999,shared=999;
        for (const auto &p:trees) if (p.t==t && p.v[0]==missing) {
            ++count;
            int d=p.v[index_of("D")],u=p.v[index_of("U")];
            bridge=min(bridge,max(d,u));
            shared=min(shared,max(d+5,u));
            if (max(d,u)<0) {
                ++negative;
                assert(t && d>=-2);
            }
        }
        cout<<"bit "<<t<<" count "<<count<<" negative "<<negative
            <<" bridge "<<bridge<<" shared "<<shared<<endl;
        assert(bridge>=-2*t && shared>=1);
    }
}
