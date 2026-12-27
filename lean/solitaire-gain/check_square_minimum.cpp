// Complete a spanning forest with a marked independent set. SquareMinimum.md.
#include "cycle_game.hpp"
#include <stdexcept>

namespace {
using namespace std;
using Count=unsigned long long;
struct Covers {
    const int n,r;
    const Bits full;
    const Forests& forest;
    Graph g{};
    Game game{};
    array<string,4> code{};
    Count bases=0,starts=0,checks=0,shortcuts=0;
    int depth=0,part=0,parts=1;
    Count index=0;

    Covers(int size,int pegs,const Forests& trees):
        n(size),r(pegs),full(bit(n)-1),forest(trees){game.memo.assign(bit(n),0);}

    // Find a reachable independent set of size r-1 or more in G.
    Bits goal(Bits may,Bits chosen,int take){
        if(!take)return game.reduces(full^chosen)?chosen:0;
        while(popcount(may)>=take){
            Bits b=may&-may;
            may^=b;
            if(auto t=goal(may&~g[countr_zero(b)],chosen|b,take-1))return t;
        }
        return 0;
    }

    void close(Bits I,Graph forbidden,int added){
        ++checks;
        depth=max(depth,added);
        game.adj=g;
        if(++game.stamp==1000000000){
            game.stamp=1;
            fill(game.memo.begin(),game.memo.end(),0);
        }
        // I minus one endpoint remains independent in every completion.
        if(game.reduces((full^I)|1)||game.reduces((full^I)|8)){
            ++shortcuts;
            return;
        }
        Bits J=0;
        for(int m=r-1;m<=n&&!J;m++)J=goal(full,0,m);
        if(!J)throw runtime_error("no blocking terminal set");
        // Some further edge must lie entirely inside J. The first one
        // is chosen here; previous choices on this list become forbidden.
        for(Bits t=J;t;t&=t-1){
            int i=countr_zero(t);
            Bits may=J&~g[i]&~forbidden[i]&~(bit(i+1)-1);
            if(I&bit(i))may&=~I;
            for(;may;may&=may-1){
                int j=countr_zero(may);
                edge(g,i,j);
                close(I,forbidden,added+1);
                g[i]^=bit(j);
                g[j]^=bit(i);
                edge(forbidden,i,j);
            }
        }
    }

    // The vertices 0 and 3 belong to I and are adjacent only in G.
    void mark(Bits may,Bits I,int left){
        if(!left){
            ++starts;
            auto old=g;
            if(r==3){
                int z=countr_zero(I^9);
                for(Bits t=(g[0]|g[3])&~I;t;t&=t-1)edge(g,countr_zero(t),z);
            }
            close(I,Graph{},0);
            g=old;
            return;
        }
        while(popcount(may)>=left){
            Bits t=may&-may;
            may^=t;
            mark(may&~g[countr_zero(t)],I|t,left-1);
        }
    }

    void build(){
        if(lexicographical_compare(code.rbegin(),code.rend(),code.begin(),code.end()))return;
        if(int(index++%parts)!=part)return;
        ++bases;
        g.fill(0);
        edge(g,0,1);edge(g,1,2);edge(g,2,3);edge(g,0,3);
        int v=4;
        for(int i=0;i<4;i++){
            vector<int> path{i};
            for(char c:code[i]){
                if(c=='('){edge(g,path.back(),v);path.push_back(v++);}
                else path.pop_back();
            }
            assert(path.size()==1);
        }
        assert(v==n);
        mark(full&~(g[0]|g[3]),9,r-2);
    }
    void enumerate(int i,int left){
        for(int j=i==3?left:0;j<=left;j++)for(auto& t:forest[j]){
            code[i]=t;
            if(i==3)build();
            else enumerate(i+1,left-j);
        }
    }
    void run(){
        enumerate(0,n-4);
        cout<<n<<" "<<r<<" forests "<<bases<<" marks "<<starts<<" checks "<<checks
            <<" shortcuts "<<shortcuts<<" depth "<<depth<<endl;
    }
};
} // namespace

int main(int argc,char**argv){
    if(argc!=4&&argc!=6)return 1;
    int r=std::stoi(argv[1]),lo=std::stoi(argv[2]),hi=std::stoi(argv[3]);
    if(r<3||r>6||lo<r+2||lo>hi||hi>15)return 1;
    auto f=forests(hi-4);
    for(int n=lo;n<=hi;n++){
        Covers c(n,r,f);
        if(argc==6){
            c.part=std::stoi(argv[4]);c.parts=std::stoi(argv[5]);
            if(c.part<0||c.parts<=c.part)return 1;
            std::cout<<"part "<<c.part<<" of "<<c.parts<<" ";
        }
        c.run();
    }
}
