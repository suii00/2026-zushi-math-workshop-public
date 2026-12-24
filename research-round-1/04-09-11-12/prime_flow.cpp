// Max-flow certificates for Sun's prime circle conjecture, with exact
// bipartite 2-edge switches to merge components when a switch exists.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <queue>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;

struct Arc {int to, reverse, capacity;};
struct Dinic {
    vector<vector<Arc>> graph;
    vector<int> level, next;
    explicit Dinic(int n):graph(n),level(n),next(n) {}
    void add(int u,int v,int cap) {
        int i=graph[u].size(),j=graph[v].size();
        graph[u].push_back({v,j,cap}); graph[v].push_back({u,i,0});
    }
    bool levels(int source,int target) {
        fill(level.begin(),level.end(),-1);
        queue<int> q; q.push(source); level[source]=0;
        while(!q.empty()) {
            int u=q.front();q.pop();
            for(auto e:graph[u]) if(e.capacity && level[e.to]<0) {
                level[e.to]=level[u]+1;q.push(e.to);
            }
        }
        return level[target]>=0;
    }
    int push(int u,int target,int amount) {
        if(u==target) return amount;
        for(int& i=next[u];i<int(graph[u].size());++i) {
            auto& e=graph[u][i];
            if(!e.capacity || level[e.to]!=level[u]+1) continue;
            int delta=push(e.to,target,min(amount,e.capacity));
            if(delta) {e.capacity-=delta;graph[e.to][e.reverse].capacity+=delta;return delta;}
        }
        return 0;
    }
    int maximum(int s,int t) {
        int total=0;
        while(levels(s,t)) {
            fill(next.begin(),next.end(),0);
            while(int delta=push(s,t,10000)) total+=delta;
        }
        return total;
    }
};

struct Components {
    vector<int> parent;
    explicit Components(int n):parent(n+1) {iota(parent.begin(),parent.end(),0);}
    int find(int v) {return parent[v]==v?v:parent[v]=find(parent[v]);}
    void join(int u,int v) {parent[find(u)]=find(v);}
};

int main() {
    constexpr int largest=1001;
    vector<bool> prime(largest*largest+1,true);
    prime[0]=prime[1]=false;
    for(int p=2;p*p<int(prime.size());++p) if(prime[p])
        for(int k=p*p;k<int(prime.size());k+=p) prime[k]=false;
    for(int n=13;n<=largest;n=(n==13?503:n+2)) {
        Dinic net(n+2);
        for(int o=1;o<=n;o+=2) {
            net.add(0,o,(o==1 || o==3)?1:2);
            for(int e=2;e<=n;e+=2) if(prime[o*e-1]) net.add(o,e,1);
        }
        for(int e=2;e<=n;e+=2) net.add(e,n+1,2);
        int flow=net.maximum(0,n+1);
        if(flow!=n-1) {
            // levels() from the unsuccessful final BFS encodes a minimum cut.
            cout<<"cut "<<n<<" "<<flow;
            for(int i=0;i<=n;++i) if(net.level[i]>=0) cout<<" "<<i;
            cout<<" |";
            for(int o=1;o<=n;o+=2)
                for(auto arc:net.graph[o])
                    if(arc.to!=0 && arc.capacity==0) cout<<" "<<o<<" "<<arc.to;
            cout<<"\n";
            continue;
        }
        vector<pair<int,int>> edges;
        for(int o=1;o<=n;o+=2)
            for(auto arc:net.graph[o])
                if(arc.to!=0 && arc.capacity==0) edges.push_back({o,arc.to});
        assert(int(edges.size())==flow);
        int switches=0;
        while(true) {
            Components cc(n); cc.join(1,3);
            for(auto [o,e]:edges) cc.join(o,e);
            if(all_of(edges.begin(),edges.end(),[&](auto edge){return cc.find(edge.first)==cc.find(1);})) break;
            bool joined=false;
            for(size_t i=0;i<edges.size() && !joined;++i) {
                auto [a,b]=edges[i];
                for(size_t j=i+1;j<edges.size();++j) {
                    auto [c,d]=edges[j];
                    if(cc.find(a)!=cc.find(c) && prime[a*d-1] && prime[c*b-1]) {
                        swap(edges[i].second,edges[j].second);
                        ++switches;joined=true;break;
                    }
                }
            }
            if(!joined) throw runtime_error("disconnected cover cannot be merged by one switch");
        }
        vector<vector<int>> adj(n+1);
        adj[1].push_back(3);adj[3].push_back(1);
        for(auto [o,e]:edges) {adj[o].push_back(e);adj[e].push_back(o);}
        int previous=0,current=1;
        cout<<"circle "<<n<<" "<<flow<<" "<<switches;
        for(int i=0;i<n;++i) {
            assert(adj[current].size()==2);
            cout<<" "<<current;
            int next=adj[current][0]==previous ? adj[current][1] : adj[current][0];
            previous=current;current=next;
        }
        assert(current==1);cout<<"\n";
    }
}
