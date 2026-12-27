// Exact rank interval when the optimal terminal complement has size 7.
// See SevenRank.md. The two fixed inner vertices are 0,1 and xy is 7-8.
#define SQUARE_PLAY_LIBRARY
#include "check_six_holes.cpp"

namespace {
using namespace std;
struct Bound {
    Plays p{7,14};
    Graph g{};
    Game solver{};
    int n=0,old=0,small=0;
    array<int,9> classes{};

    bool passes(){
        solver.adj=g;
        ++solver.stamp;
        assert(solver.stamp<1000000000);
        return !solver.reduces(p.start|p.x)&&!solver.reduces(p.start|p.y);
    }
    void add(int i,Bits t){
        for(;t;t&=t-1)edge(g,i,countr_zero(t));
    }
    void report(const string& tag,int size,Bits mask){
        cout<<tag<<" "<<size<<" "<<mask;
        for(int i=0;i<size;i++)for(int j=i+1;j<size;j++)
            if(g[i]&bit(j))cout<<" "<<i<<"-"<<j;
        cout<<"\n";
    }

    // Force the union of new neighbourhoods to hit every terminal
    // set of size >= n-8. Use minimum cost over the 128 possible unions.
    void bounds(){
        ++old;
        Bits full=bit(n)-1;
        int beta=1-n;
        for(int u=0;u<n;u++)beta+=popcount(g[u] & (bit(u)-1));
        assert(beta>=2);
        array<bool,128> blocked{};
        for(Bits a=0;a<=full;a++)if(popcount(a)<=8){
            bool cover=true;
            for(Bits v=full^a;v;v&=v-1)if(g[countr_zero(v)]&~a){cover=false;break;}
            if(cover&&solver.reduces(a))
                for(Bits t=0;t<128;t++)if(!(t&~a))blocked[t]=true;
        }
        array<int,128> dp;
        dp.fill(99);dp[0]=0;
        Bits leaves=0;
        vector<Bits> valid;
        auto core=g;
        for(Bits t=1;t<128;t++){
            add(n,t);
            if(passes()){
                assert(popcount(t)<=3);
                if(has_single_bit(t))leaves|=t;
                valid.push_back(t);
                for(Bits a=0;a<128;a++)
                    dp[a|t]=min(dp[a|t],dp[a]+3-popcount(t));
            }
            g=core;
        }
        int cost=99;
        for(Bits t=0;t<128;t++)if(!blocked[t]){
            cost=min(cost,dp[t]);
            if(beta==2&&!(t&~leaves)&&n+popcount(t)<=16){
                // Every extra vertex is a leaf. There is no room for repeats.
                assert(n+popcount(t)==16);
                int size=n;
                for(Bits v=t;v;v&=v-1)add(size++,v&-v);
                report("small",size,t);
                g=core;
                ++small;
            }
        }
        if(cost==99){++classes[8];return;}
        int deficit=2*n-22-beta+cost;
        assert(0<=deficit&&deficit<=7);
        ++classes[deficit];
        if(!deficit){
            report("core",n,cost);
            cout<<"types";
            for(auto t:valid)cout<<" "<<t;
            cout<<"\nunions";
            for(Bits t=0;t<128;t++)if(!blocked[t]&&dp[t]==cost)cout<<" "<<t;
            cout<<"\n";
        }
    }
    void more(int first){
        bounds();
        for(int l=first;l<7*n;l++){
            int u=l/n,v=l%n;
            if(u<v&&!(g[u]&bit(v))){
                auto save=g;
                edge(g,u,v);
                if(passes())more(l+1);
                g=save;
            }
        }
    }
    void run(){
        solver.memo.assign(bit(15),0);
        p.inspect=[this](const Graph& graph,int size){
            g=graph;n=size;
            assert(passes());
            more(0);
        };
        p.run();
        assert(old==1542&&small==2);
        cout<<"cores "<<old<<" small "<<small<<" deficits";
        for(int j:classes)cout<<" "<<j;
        cout<<endl;
    }
};
} // namespace
int main(){Bound b;b.run();}
