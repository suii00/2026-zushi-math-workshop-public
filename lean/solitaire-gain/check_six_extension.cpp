// SixExtension.md. Independent finite check without restricting z to the templates.
#include "cycle_game.hpp"

namespace {
using namespace std;
struct Sample {
    Game game;
    Graph base;
    int n;
    Bits witness(Bits may,Bits chosen,int need){
        if(!need)return game.reduces(game.full^chosen)?chosen:0;
        while(popcount(may)>=need){
            Bits b=may&-may;
            may^=b;
            if(auto t=witness(may&~base[countr_zero(b)],chosen|b,need-1))return t;
        }
        return 0;
    }
    bool search(Bits neighbours,Bits forbidden){
        auto g=base;
        for(Bits q=neighbours;q;q&=q-1)edge(g,countr_zero(q),n);
        game.adj=g;
        ++game.stamp;
        if(game.terminal(bit(n)-1,0,n-7))return false;
        Bits j=witness((bit(n)-1)&~neighbours,bit(n),n-8);
        if(!j){
            if(neighbours&&game.best(g,n+1)==n-8){
                g[6]^=bit(7);g[7]^=bit(6);
                if(game.best(g,n+1)==n-6)return true;
            }
            j=bit(n)-1; // No pruning. Try all remaining neighbours.
        }
        for(Bits q=j&~forbidden&~neighbours&(bit(n)-1);q;q&=q-1){
            if(search(neighbours|(q&-q),forbidden))return true;
            forbidden|=q&-q;
        }
        return false;
    }
    void run(){
        int yes,m;
        int counts[19][2]={};
        game.memo.assign(bit(19),0);
        while(cin>>n){
            assert(cin>>yes>>m);
            assert(15<=n&&n<=18);
            game.full=bit(n+1)-1;
            base.fill(0);
            for(int i=0;i<m;i++){
                int a,b;
                assert(cin>>a>>b);
                assert(0<=a&&a<b&&b<n&&!(base[a]&bit(b)));
                edge(base,a,b);
            }
            assert(base[6]&bit(7));
            bool ok=search(0,0);
            assert(ok==yes);
            ++counts[n][ok];
        }
        assert(cin.eof());
        const int totals[]={4,32,145,489};
        for(int i=15;i<=18;i++){
            assert(counts[i][0]+counts[i][1]==totals[i-15]);
            assert(counts[i][0]==(i-14)*(i-11));
            cout<<i<<" "<<counts[i][0]<<" "<<counts[i][1]<<endl;
        }
    }
};
} // namespace
int main(){Sample().run();}
