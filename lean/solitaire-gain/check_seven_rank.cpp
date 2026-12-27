// SevenRank.md and EightRank.md. Ordinary entry point: seven holes.
// Inner vertices 0,1 and deleted edge K-(K+1).
#ifndef SQUARE_BOUND_LIBRARY
#define SQUARE_PLAY_LIBRARY
#include "check_six_holes.cpp"
#endif

namespace {
using namespace std;
template<int K> struct Bound {
    static_assert(K==7||K==8);
    static constexpr Bits size=bit(K);
    static constexpr int bins=K==7?8:32;
    Plays p{K,2*K};
    Graph g{};
    Game solver{};
    int n=0,old=0,small=0;
    array<int,bins+1> classes{};

    bool passes(){
        solver.adj=g;
        if(++solver.stamp==1000000000){
            fill(solver.memo.begin(),solver.memo.end(),0);
            solver.stamp=1;
        }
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
    // set of size >= n-K-1. Minimize the cost over all possible unions.
    void bounds(){
        ++old;
        Bits full=bit(n)-1;
        int beta=1-n;
        for(int u=0;u<n;u++)beta+=popcount(g[u] & (bit(u)-1));
        assert(beta>=2);
        array<bool,size> blocked{};
        for(Bits a=0;a<=full;a++)if(popcount(a)<=K+1){
            bool cover=true;
            for(Bits v=full^a;v;v&=v-1)if(g[countr_zero(v)]&~a){cover=false;break;}
            if(cover&&solver.reduces(a))
                for(Bits t=0;t<size;t++)if(!(t&~a))blocked[t]=true;
        }
        array<int,size> dp;
        dp.fill(99);dp[0]=0;
        Bits leaves=0;
        vector<Bits> valid;
        auto core=g;
        for(Bits t=1;t<size;t++){
            add(n,t);
            if(passes()){
                assert(popcount(t)<=K-4);
                if(has_single_bit(t))leaves|=t;
                valid.push_back(t);
                for(Bits a=0;a<size;a++)
                    dp[a|t]=min(dp[a|t],dp[a]+K-4-popcount(t));
            }
            g=core;
        }
        int cost=99;
        for(Bits t=0;t<size;t++)if(!blocked[t]){
            cost=min(cost,dp[t]);
            if(K==7&&beta==2&&!(t&~leaves)&&n+popcount(t)<=16){
                // Every extra vertex is a leaf. There is no room for repeats.
                assert(n+popcount(t)==16);
                int size=n;
                for(Bits v=t;v;v&=v-1)add(size++,v&-v);
                report("small",size,t);
                g=core;
                ++small;
            }
        }
        if(cost==99){++classes[bins];return;}
        int deficit=(K-5)*(n-K-6)+4-beta+cost;
        assert(0<=deficit&&deficit<bins);
        ++classes[deficit];
        if(!deficit){
            report("core",n,cost);
            cout<<"types";
            for(auto t:valid)cout<<" "<<t;
            cout<<"\nunions";
            for(Bits t=0;t<size;t++)if(!blocked[t]&&dp[t]==cost)cout<<" "<<t;
            cout<<"\n";
        }
    }
    void more(int first){
        bounds();
        for(int l=first;l<K*n;l++){
            int u=l/n,v=l%n;
            if(u<v&&!(g[u]&bit(v))){
                auto save=g;
                edge(g,u,v);
                if(passes())more(l+1);
                g=save;
            }
        }
    }
    void run(function<void(const Graph&,int)> check={}){
        solver.memo.assign(bit(2*K+1),0);
        p.inspect=[this,&check](const Graph& graph,int order){
            if(check)check(graph,order);
            g=graph;n=order;
            assert(passes());
            more(0);
        };
        p.run();
        if(K==7)assert(old==1542&&small==2);
        cout<<"cores "<<old<<" small "<<small<<" deficits";
        for(int j:classes)cout<<" "<<j;
        cout<<endl;
    }
};
} // namespace
#ifndef SQUARE_BOUND_LIBRARY
int main(){Bound<7> b;b.run();}
#endif
