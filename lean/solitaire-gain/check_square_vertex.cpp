// SquareVertex.md. Is there an exceptional neighbourhood of a new point?
#include "cycle_game.hpp"

namespace {
using namespace std;
struct Extension {
    const int n,goal;
    int tests=0;
    Graph base{};
    Game game,reverse_game;
    array<int,max_n> level{};

    Extension(int old,int target):n(old),goal(target){
        game.full=bit(n+1)-1;
        game.memo.assign(bit(n+1),0);
    }
    // New point n is already chosen. At this call all its neighbours
    // have been excluded from the available old points.
    Bits witness(Bits may,Bits chosen,int need){
        if(!need)return game.reduces(game.full^chosen)?chosen:0;
        while(popcount(may)>=need){
            Bits b=may&-may;
            may^=b;
            if(auto t=witness(may&~base[countr_zero(b)],chosen|b,need-1))return t;
        }
        return 0;
    }
    void search(Bits neighbours,Bits forbidden){
        ++tests;++level[popcount(neighbours)];
        game.adj=base;
        for(Bits q=neighbours;q;q&=q-1)edge(game.adj,countr_zero(q),n);
        ++game.stamp;
        if(game.terminal(bit(n)-1,0,goal))return;
        Bits j=witness((bit(n)-1)&~neighbours,bit(n),goal-1);
        assert(j); // A terminal of exactly the stated size always suffices.
        for(Bits q=j&~forbidden&~neighbours&(bit(n)-1);q;q&=q-1){
            search(neighbours|(q&-q),forbidden);
            forbidden|=q&-q;
        }
    }
    // Recompute all deletions in the opposite direction to the Python test.
    Bits removable(){
        Bits good=0;
        for(int v=0;v<17;v++){
            if(v==8||v==9)continue;
            Graph g{};
            for(int i=0;i<17;i++)for(int j=i+1;j<17;j++)
                if(v!=i&&v!=j&&(base[i]&bit(j)))edge(g,i-(i>v),j-(j>v));
            int x=8-(8>v),y=x+1;
            assert(g[x]&bit(y));
            auto h=g;
            h[x]^=bit(y);h[y]^=bit(x);
            Bits seen=1;
            for(int t=0;t<16;t++)for(int i=0;i<16;i++)
                if(seen&bit(i))seen|=h[i];
            if(seen!=bit(16)-1)continue;
            bool square=false;
            for(int a=0;a<16;a++)if((h[x]&bit(a))&&(h[y]&h[a]))square=true;
            if(square&&reverse_game.best(g,16)==7&&reverse_game.best(h,16)==9)
                good|=bit(v);
        }
        return good;
    }
    void run(int count){
        for(int i=0;i<count;i++){
            base.fill(0);
            int m;assert(cin>>m);
            for(int j=0;j<m;j++){
                int a,b;
                assert(cin>>a>>b);
                assert(0<=a&&a<b&&b<n&&!(base[a]&bit(b)));
                edge(base,a,b);
            }
            if(n==17){
                Bits expected;
                assert(cin>>expected);
                assert(removable()==expected);
            }
            search(0,0);
        }
        cout<<"graphs "<<count<<" tests "<<tests<<" levels";
        for(int j=0;j<=n;j++)if(level[j])cout<<" "<<j<<":"<<level[j];
        cout<<endl;
    }
};
} // namespace

int main(){
    Extension(15,8).run(4);
    Extension(15,7).run(9);
    Extension(17,8).run(1254);
    int x;
    assert(!(std::cin>>x)&&std::cin.eof());
}
