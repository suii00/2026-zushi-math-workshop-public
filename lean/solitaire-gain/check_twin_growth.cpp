// TwinGrowth.md. Check all sets of at least 9,17,25 repeatable types.
#define SQUARE_PLAY_LIBRARY
#include "check_six_holes.cpp"

namespace {
using namespace std;
using Wide=unsigned long long;
constexpr Wide one(int j){return Wide(1)<<j;}

struct Types {
    int k,goal;
    Plays plays;
    Game game;
    vector<Bits> types;
    vector<pair<int,int>> excluded;
    int tested=0,pass=0,forms=0,most=0;
    explicit Types(int k):k(k),goal(8*k-39),plays(k,2*k){
        game.memo.assign(bit(2*k+2),0);
    }
    void add(int i,Bits t){
        for(;t;t&=t-1)edge(game.adj,i,countr_zero(t));
    }
    bool possible(){
        ++game.stamp;
        return !game.reduces(plays.start|plays.x)&&!game.reduces(plays.start|plays.y);
    }
    void split(Wide alive){
        if(popcount(alive)<goal)return;
        for(auto [i,j]:excluded)if((alive&one(i))&&(alive&one(j))){
            split(alive^one(i));
            if(i!=j)split(alive^one(j));
            return;
        }
        assert(popcount(alive)==goal);
        ++forms;
        cout<<"form "<<k;
        for(int i=0;i<k+2;i++)cout<<" "<<(plays.g[i]&(bit(k+2)-1));
        cout<<" |";
        for(;alive;alive&=alive-1)cout<<" "<<types[countr_zero(alive)];
        cout<<endl;
    }
    void inspect(const Graph& graph,int n){
        types.clear();excluded.clear();
        for(Bits d=1;d<bit(k);d++){
            game.adj=graph;add(n,d);
            if(possible())types.push_back(d);
        }
        const int m=types.size();
        most=max(most,m);
        if(m<goal)return;
        ++tested;
        assert(m<64);
        for(int i=0;i<m;i++)for(int j=0;j<=i;j++){
            game.adj=graph;add(n,types[i]);add(n+1,types[j]);
            if(!possible())excluded.emplace_back(i,j);
        }
        int before=forms;
        split(one(m)-1);
        pass+=before<forms;
    }
    void run(){
        plays.inspect=[this](const Graph& graph,int n){inspect(graph,n);};
        plays.run();
        cout<<"summary "<<k<<" max "<<most<<" tested "<<tested
            <<" survivors "<<pass<<" leaves "<<forms<<endl;
    }
};
} // namespace
int main(){
    for(int k:{6,7,8})Types(k).run();
}
