// A 25-vertex leafless cactus of rank four. Exact minimum costs with and
// without a second opportunity to use U. C is free in unrestricted mode.
#include <array>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

void require(bool ok){if(!ok)throw logic_error("invalid two-U check");}
using Mask=unsigned int;
constexpr int n=25, root=5;
constexpr Mask full=(1u<<n)-1, mark=1u<<root;
array<Mask,n> adj{};
void path(initializer_list<int> vertices){
    int v=-1;
    for(int w:vertices){
        if(v>=0){
            require(v!=w&&!(adj[v]>>w&1));
            adj[v]|=1u<<w;
            adj[w]|=1u<<v;
        }
        v=w;
    }
}

bool stable(Mask s){
    for(Mask rest=s;rest;rest&=rest-1)
        if(adj[countr_zero(rest)]&s)return false;
    return true;
}

int alpha(Mask s){
    if(!s)return 0;
    int i=countr_zero(s);
    s&=s-1;
    return max(alpha(s),1+alpha(s&~adj[i]));
}

struct Jump{Mask need,land;};
vector<Jump> moves;
enum Mode{OneU,OneD,TwoU,OnlyU,Paid,Unlimited};
int solve(Mode mode){
    vector<unsigned char> seen(full+1);
    vector<Mask> now,next;
    int stamp=1;
    auto add=[&](vector<Mask>& q,Mask s){
        if(seen[s]!=stamp){seen[s]=stamp;q.push_back(s);}
    };
    add(now,full);
    long long count=0;
    for(int cost=0;!now.empty();++cost){
        // First close the whole layer under C. Its output has a full root.
        if(mode==Unlimited){
            size_t size=now.size();
            for(size_t j=0;j<size;j++)add(now,now[j]|mark);
        }
        count+=now.size();
        for(Mask s:now)if(stable(s)){
            cout<<"cost "<<cost<<" states through layer "<<count<<endl;
            return cost;
        }
        // With a cap of two U moves, distinguish histories at different
        // costs: the number already spent is n minus cost minus size.
        if(mode==TwoU)++stamp;
        for(Mask s:now){
            for(auto [need,land]:moves)
                if((s&need)==need&&!(s&land))add(next,s^need^land);
            if(!(s&mark)||((mode==OneU||mode==OneD)&&cost>0))continue;
            if(mode==TwoU&&n-cost-popcount(s)>=2)continue;
            if(mode==OneD||mode==Paid||mode==Unlimited)add(next,s^mark); // D
            if(mode!=OneD){
                for(Mask b=adj[root];b;b&=b-1){
                    Mask t=b&-b;
                    // U at an occupied neighbour, L at an empty one.
                    if((s&t)||mode==Paid||mode==Unlimited)add(next,s^mark^t);
                }
            }
        }
        now.clear();
        swap(now,next);
    }
    throw logic_error("no terminal position");
}

void replay(const int steps[][3], int count, int cost, int pegs){
    Mask s=full;
    for(int i=0;i<count;i++){
        auto [a,b,c]=steps[i];
        if(a<0){
            require(!(s&mark)); // C
            s|=mark;
            continue;
        }
        require((adj[a]>>b&1)&&(s>>a&1)&&(s>>b&1));
        if(c<0)require(b==root);
        else{
            require((adj[b]>>c&1)&&!(s>>c&1));
            s|=1u<<c;
        }
        s^=(1u<<a)|(1u<<b);
        --cost;
    }
    require(!cost&&stable(s)&&popcount(s)==pegs);
}

void witness(){
    const int steps[][3]={
        {24,5,-1},{22,23,24},{12,1,22},{21,4,12},{20,3,21},
        {18,19,20},{10,11,5},{24,5,-1},{0,9,10},{7,6,0},
        {8,0,6},{2,17,4},{15,14,2},{16,2,17},{4,17,2}
    };
    const int optimal[][3]={
        {11,5,-1},{-1,-1,-1},{9,10,11},{6,0,9},{8,7,6},
        {24,5,-1},{22,23,24},{12,1,22},{13,4,12},{2,17,4},
        {21,4,13},{18,3,21},{15,14,2},{16,2,14},{20,19,18}
    };
    replay(steps,size(steps),15,8);
    replay(optimal,size(optimal),14,10);
}

int main(){
    path({0,6,7,8,0});
    path({0,9,10,11,5});
    path({1,12,4,13,1});
    path({2,14,15,16,2});
    path({2,17,4});
    path({3,18,19,20,3});
    path({3,21,4});
    path({1,22,23,24,5});
    for(int b=0;b<n;b++)for(int a=0;a<n;a++)if(adj[b]>>a&1)
        for(int c=0;c<n;c++)if(a!=c&&(adj[b]>>c&1))
            moves.push_back({(1u<<a)|(1u<<b),1u<<c});
    require(alpha(full)==14);
    witness();
    require(solve(OneU)==16);
    require(solve(OneD)==16);
    cout<<"up to two U"<<endl;
    require(solve(TwoU)==15);
    cout<<"only U"<<endl;
    require(solve(OnlyU)==15);
    cout<<"no C"<<endl;
    require(solve(Paid)==15);
    cout<<"unrestricted"<<endl;
    int m=solve(Unlimited);
    require(m==14);
    cout<<"m "<<m<<" d "<<m+alpha(full)-n<<endl;
}
