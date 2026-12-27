// Small complements of terminal configurations. See SixHoles.md.
// 0,1 are the two inner vertices, k,k+1 the endpoints of the missing edge.
#include "cycle_game.hpp"
#include <functional>

namespace {
using namespace std;
using Count=unsigned long long;

struct Plays {
    const int k,cap;
    const Bits start,x,y;
    Graph g{};
    Game game{};
    vector<array<int,3>> word;
    Count ends=0,failed=0;
    function<void(const Graph&,int)> inspect;

    Plays(int holes,int bound):k(holes),cap(bound),start(bit(k)-1),x(bit(k)),y(bit(k+1)){
        game.memo.assign(bit(cap),0);
        edge(g,k,0);edge(g,0,1);edge(g,1,k+1);edge(g,k,k+1);
    }
    void fresh(){
        if(++game.stamp==1000000000){
            game.stamp=1;
            fill(game.memo.begin(),game.memo.end(),0);
        }
    }
    bool survives(){
        fresh();
        game.adj=g;
        return !game.reduces(start|x)&&!game.reduces(start|y);
    }
    void finish(Bits live,int n){
        // In a connected graph of order >= 3, two pegs can be
        // reduced iff they are adjacent. There is no last label.
        int i=countr_zero(live),j=bit_width(live)-1;
        if(i>=k)return;
        ++ends;
        auto old=g;
        edge(g,i,j);
        if(survives()){
            ++failed;
            if(inspect){inspect(g,n);g=old;return;}
            cout<<"word "<<k<<" "<<n;
            for(auto [a,b,c]:word)cout<<" "<<a<<" "<<b<<" "<<c;
            cout<<" "<<i<<" "<<j<<"\n";
        }
        g=old;
    }
    // The first appearances of vertices of the two unmarked sets
    // are in increasing order. 'used' counts introduced starting pegs.
    Bits allowed(int used)const{
        return ~start|(bit(used+(used<k))-1);
    }
    int added(int used,int i)const{return i<k?max(used,i+1):used;}
    void visit(Bits live,int used,int n){
        if(popcount(live)==2){finish(live,n);return;}
        for(Bits a=live&allowed(used);a;a&=a-1){
            int i=countr_zero(a),u=added(used,i);
            for(Bits b=(live^bit(i))&allowed(u);b;b&=b-1){
                int j=countr_zero(b),v=added(u,j);
                if(i>=k&&j>=k)continue;
                int bound=j>=k?k:n+(n<cap);
                for(Bits c=~live&(bit(bound)-1);c;c&=c-1){
                    int r=countr_zero(c);
                    auto old=g;
                    edge(g,i,j);edge(g,j,r);
                    word.push_back({i,j,r});
                    visit(live^bit(i)^bit(j)^bit(r),v,max(n,r+1));
                    word.pop_back();
                    g=old;
                }
            }
        }
    }
    void run(){
        visit(start,2,k+2);
        cout<<"ends "<<k<<" "<<ends<<" failed "<<failed<<endl;
    }
};
} // namespace

#ifndef SQUARE_PLAY_LIBRARY
int main(){
    for(int k=2;k<=6;k++)Plays(k,2*k).run();
}
#endif
