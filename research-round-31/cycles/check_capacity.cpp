#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
// Capacity.md §6. Root 0. A move consumes holes in take and produces holes in give.
using namespace std;
namespace {
using Edge=array<int,2>;
struct Tree{
    int n;
    vector<Edge> edges;
};
struct Move{
    int take,give;
};
struct Board{
    vector<int> adj;
    vector<Move> moves;
    vector<int> dist;
    int n;
    explicit Board(const Tree& t):adj(t.n,0),n(t.n){
        for(auto [j,k]:t.edges){
            adj[j]|=1<<k;
            adj[k]|=1<<j;
        }
        moves.push_back({0,1});  // D
        for(int j=0;j<n;j++)for(int i=0;i<n;i++) if(adj[j]>>i&1){
            if(!j){
                moves.push_back({0,1|(1<<i)});  // U
                moves.push_back({1<<i,1});  // L
            }
            for(int k=0;k<n;k++) if(k!=i&&(adj[j]>>k&1))
                moves.push_back({1<<i,(1<<j)|(1<<k)});
        }
    }
    // Return min(optimum,limit). All boards fit in 11 ternary digits.
    int solve(int cap,int limit) {
        vector<int> pow(n+1,1),start(1,0);
        for(int i=0;i<n;i++)pow[i+1]=(cap+1)*pow[i];
        dist.assign(pow[n],limit);
        dist[0]=0;
        vector<int> cur;
        for(int d=0;d<limit;d++){
            cur.swap(start);
            start.clear();
            for(int s:cur){
                if(dist[s]<d)continue;
                int occ=0,full=0,dup=0,r=s;
                for(int i=0;i<n;i++){
                    int c=r%(cap+1);r/=cap+1;
                    if(c)occ|=1<<i;
                    if(c==cap)full|=1<<i;
                    if(c>=2)dup++;
                }
                bool ok=!dup;
                for(int i=0;i<n&&ok;i++)if(!(occ>>i&1)&&(adj[i]&~occ))ok=false;
                if(ok)return d;
                if(d+1>=limit)continue;
                for(auto [take,give]:moves){
                    if((take&occ)!=take||give&full)continue;
                    int v=s;
                    for(int i=0;i<n;i++)v+=pow[i]*(((give>>i)&1)-((take>>i)&1));
                    // After each paid move, allow every number of free C moves.
                    for(;;){
                        if(dist[v]>d+1){dist[v]=d+1;start.push_back(v);}
                        if(!(v%(cap+1)))break;
                        v--;
                    }
                }
            }
        }
        return limit;
    }
};
vector<Tree> trees{{1,{}}};
// Isomorphism classes at the children of 0 form a sorted multiset.
void gen(int n,int rem,int begin,vector<Edge> edges) {
    if(!rem){trees.push_back({n,edges});return;}
    for(int j=begin;j<int(trees.size())&&trees[j].n<=rem;j++){
        auto t=trees[j];
        int p=n-rem;
        auto more=edges;
        more.push_back({0,p});
        for(auto[a,b]:t.edges)more.push_back({p+a,p+b});
        gen(n,rem-t.n,j,more);
    }
}
}
int main(){
    const array<int,12> counts{0,1,1,2,4,9,20,48,115,286,719,1842};
    for(int n=2;n<=11;n++){
        int first=trees.size();
        gen(n,n-1,0,{});
        int dif=0;
        for(int j=first;j<int(trees.size());j++){
            Board b(trees[j]);
            int m1=b.solve(1,n+1);
            assert(m1<=n);
            int m2=b.solve(2,m1);
            if(m2<m1){
                assert(n==11&&m1==6&&m2==5);
                dif++;
                cout<<"gap "<<n<<" "<<m1<<" "<<m2<<" ";
                for(auto [a,z]:trees[j].edges)cout<<a<<"-"<<z<<" ";
                cout<<endl;
            }
        }
        assert(int(trees.size())-first==counts[n]);
        assert(dif==(n==11?2:0));
        cout<<"n "<<n<<" "<<trees.size()-first<<" "<<dif<<endl;
    }
}
