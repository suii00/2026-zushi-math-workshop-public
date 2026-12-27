// Rank four with an arbitrary tree attached at the root. See RootStation.md.
#include <deque>
#define TWIN_LIBRARY
#include "check_twin_root.cpp"

namespace station {
using namespace outside;
Count corners=0,exceptions=0,replayed=0;
constexpr int minimum=5;
int smallest=100,largest=0;

// A second check of the corners requiring the full set of root operations.
// The initial full board has no jump, but it is not independent.
int cost(){
    assert(n<=22);
    vector<int> distance(1<<n,1000);
    deque<int> todo;
    int full=(1<<n)-1;
    todo.push_back(full);distance[full]=0;
    while(!todo.empty()){
        int s=todo.front();todo.pop_front();
        auto relax=[&](int t,int c){
            if(distance[t]>distance[s]+c){
                distance[t]=distance[s]+c;
                if(c)todo.push_back(t);else todo.push_front(t);
            }
        };
        relax(s^(1<<x),(s>>x)&1);
        if((s>>x)&1)
            for(int i=0;i<deg[x];i++)relax(s^(1<<x)^(1<<adj[x][i]),1);
        bool terminal=s!=full;
        for(int i=0;i<nm;i++){
            auto z=moves[i];
            if(((s>>z.b)&1)&&(((s>>z.s1)^(s>>z.s2))&1)){
                relax(s^int(z.vertices),1);terminal=false;
            }
        }
        if(terminal)return distance[s];
    }
    assert(false);return 0;
}

void visit(int flex,int alpha){
    prepare();++corners;
    int lock=0,medium=0;
    for(int j=0;j<m;j++){
        if(h[j]>=4&&(flex>>j&1))lock|=1<<j;
        if(h[j]>=2&&(flex>>j&1))medium|=1<<j;
    }
    int support=-1,score=-1;
    Proof chosen{};
    for(int i=0;i<8192;i++){
        if(support>=0&&i>=12&&(i>=48||(support&medium)==medium))break;
        Proof z{};play(i,flex,alpha,z);
        int raw=n-5*(z.len+alpha-n);
        if(raw<minimum||(z.support&lock)!=lock)continue;
        int value=popcount(unsigned(z.support))+16*popcount(unsigned(z.support&medium));
        if(value>score){support=z.support;score=value;chosen=z;}
        if(support==flex)break;
    }
    if(support<0){
        // Settle this corner only. Iterate on every strictly larger part.
        ++exceptions;
        assert(n<=19&&n>=minimum);
        ::best.assign(bit(n),-1);
        assert(extra(bit(n)-1,n-alpha+(n-minimum)/5));
        int slack=n-5*(cost()+alpha-n);
        assert(slack>=minimum);
        smallest=min(smallest,slack);largest=max(largest,n);
        support=0;
    }else{
        ++replayed;
        assert(n-5*(chosen.len+alpha-n)>=minimum);
        chosen.verify(alpha);
    }
    // Sort uncovered assignments by the first unsupported interval to grow.
    for(int left=flex&~support;left;left&=left-1){
        int j=countr_zero(unsigned(left));
        h[j]+=2;visit(flex,alpha+1);h[j]-=2;flex^=1<<j;
    }
}

// Root-fixing permutations and parallel-edge permutations as in TwinCore.
using Perm=array<int,10>;
vector<Perm> perms;
void build_group(){
    int order[7]={0,1,2,3,4,5,6};
    perms.clear();
    do{
        if(order[x]!=x)continue;
        Perm map{};
        auto rec=[&](auto&& self,int i,int left)->void{
            if(i==m){perms.push_back(map);return;}
            int l=order[u[i]],r=order[w[i]];
            if(l>r)swap(l,r);
            for(int j=0;j<m;j++)if((left>>j&1)&&l==u[j]&&r==w[j]){
                map[i]=j;self(self,i+1,left^(1<<j));
            }
        };
        rec(rec,0,(1<<m)-1);
    }while(next_permutation(order,order+v));
    assert(!perms.empty());
}
bool first(int b){
    for(const auto &perm:perms){
        int c=0;
        for(int i=0;i<m;i++)if(b>>i&1)c|=1<<perm[i];
        if(c<b)return false;
    }
    return true;
}
void run(){
    int total=0,remaining=0;
    while(cin>>row>>v>>a>>p>>lower){
        assert(v>=2&&v<=7&&0<=a&&a<v);
        m=v+3;
        for(int j=0;j<m;j++){
            int c;assert(cin>>c);u[j]=c/10;w[j]=c%10;
            assert(0<=u[j]&&u[j]<=w[j]&&w[j]<v);
        }
        x=a;counter++;
        build_group();

        for(int b=0;b<(1<<m);b++){
            if(!first(b))continue;
            int bias=0;++total;
            for(int i=0;i<m;i++){
                h[i]=b>>i&1;
                if(u[i]==w[i]||(!h[i]&&(lower>>i&1)))h[i]+=2;
                for(int j=0;j<i;j++)if(u[i]==u[j]&&w[i]==w[j]&&!h[j]&&!h[i])h[i]=2;
                bias+=(h[i]+1)/2;
            }
            int mx=-1,without=-1,common=0;
            for(int r=0;r<(1<<v);r++){
                int y=popcount(unsigned(r));
                for(int j=0;j<m;j++)y-=((r>>u[j]&1)+(r>>w[j]&1)+(h[j]&1)>=2);
                mx=max(mx,y);
                if((r>>x)&1)continue;
                if(y>without){without=y;common=r;}else if(y==without)common&=r;
            }
            // The root can be omitted without decreasing alpha. After
            // omitting it every mark must still be compulsory.
            if(without<mx||(common&p)!=p)continue;
            seed=27+(++remaining);
            visit((1<<m)-1,bias+mx);
        }
    }
    assert(cin.eof()&&counter==85&&total==18873&&remaining==3358);
    assert(corners==replayed+exceptions);
    cout<<"patterns "<<remaining<<" corners "<<corners<<" attempts "<<attempts
        <<" replayed "<<replayed<<" full "<<exceptions<<" peak "<<peak
        <<" full_peak "<<largest<<" full_margin "<<smallest<<endl;
}
}
#ifndef ROOT_STATION_LIBRARY
int main(){station::run();}
#endif
