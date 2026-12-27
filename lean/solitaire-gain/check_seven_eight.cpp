// Add only edges forced by an alternative terminal position.
// See SevenEight.md. The initial labels agree with check_six_holes.cpp.
#define SQUARE_PLAY_LIBRARY
#include "check_six_holes.cpp"

namespace {
using namespace std;

struct Complete {
    const int k;
#ifdef SQUARE_BOUND_LIBRARY
    static constexpr int cap=17;
#else
    static constexpr int cap=15;
#endif
    Graph g{};
    Game game{};
    const Bits start,x,y;
    Count checks=0,shortcuts=0,hits=0;
    array<Count,cap+1> seeds{},open{};

    explicit Complete(int size):k(size),start(bit(k)-1),x(bit(k)),y(bit(k+1)){
        game.memo.assign(bit(cap),0);
    }
    // 'chosen' is independent and 'may' excludes all its neighbours.
    Bits choose(Bits may,Bits chosen,int need){
        if(!need)return game.reduces(game.full^chosen)?chosen:0;
        while(popcount(may)>=need){
            Bits b=may&-may;
            may^=b;
            if(auto t=choose(may&~g[countr_zero(b)],chosen|b,need-1))return t;
        }
        return 0;
    }

    Bits terminal(int n){
        ++checks;
        game.full=bit(n)-1;
        game.adj=g;
        if(++game.stamp==1000000000){
            game.stamp=1;
            fill(game.memo.begin(),game.memo.end(),0);
        }
        Bits I=game.full^start;
        if(game.reduces(start|x))return I^x;
        if(game.reduces(start|y))return I^y;
        // Try small intersections with the initial pegs first.
        for(int t=1;t<=k;t++)for(Bits a=1;a<=start;a++)if(popcount(a)==t){
            Bits nb=0;
            for(Bits b=a;b;b&=b-1)nb|=g[countr_zero(b)];
            if(nb&a)continue;
            Bits may=I&~nb;
            for(int r=max(n-k-1-t,0);r<=popcount(may);r++){
                if(auto s=choose(may,a,r))return s;
            }
        }
        return 0;
    }

    void close(int n,Graph forbidden){
        Bits J=terminal(n);
        if(!J){
            ++hits;
            cout<<"hit "<<n;
            for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
                if(g[i]&bit(j))cout<<" "<<i<<"-"<<j;
            cout<<"\n";
            // A still larger graph may also work. Allow every unused edge.
            J=game.full;
        }
        if(!(J&start)){++shortcuts;return;}
        ++open[n];
        for(Bits t=J&start;t;t&=t-1){
            int i=countr_zero(t);
            Bits may=J&~(bit(i+1)-1)&~forbidden[i]&~g[i];
            for(;may;may&=may-1){
                int j=countr_zero(may);
                edge(g,i,j);
                close(n,forbidden);
                g[i]^=bit(j);g[j]^=bit(i);
                edge(forbidden,i,j);
            }
            if(n<cap){
                edge(g,i,n);
                close(n+1,forbidden);
                g[i]^=bit(n);g[n]=0;
            }
        }
    }

    void run(){
        Plays p(k,cap);
        p.inspect=[this](const Graph& graph,int n){
            ++seeds[n];
            g=graph;
            close(n,Graph{});
        };
        p.run();
        cout<<"checks "<<checks<<" shortcuts "<<shortcuts<<" hits "<<hits<<endl;
        for(int n=k+2;n<=cap;n++)if(seeds[n]||open[n])
            cout<<"order "<<n<<" seeds "<<seeds[n]<<" open "<<open[n]<<endl;
    }
};
} // namespace

#ifndef SQUARE_BOUND_LIBRARY
int main(int argc,char**argv){
    if(argc!=2)return 1;
    int k=std::stoi(argv[1]);
    if(k!=7&&k!=8)return 1;
    Complete(k).run();
}
#endif
