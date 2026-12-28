// Compare all terminal subsets, including those that are not independent.
#include <algorithm>
#include <bit>
#include <cassert>
#include <functional>
#include <iostream>
#include <queue>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Assertions required
#endif

using namespace std;
namespace {
constexpr int inf=100000000;
struct Action {
    int take,put,a,b;
};

vector<int> raw(int full, const vector<Action> &steps, int e, int h) {
    // Original rules. Price a*eta+b*theta with integer multipliers.
    vector<int> d(full+1,inf);
    priority_queue<pair<int,int>,vector<pair<int,int>>,greater<>> todo;
    d[full]=0;
    todo.emplace(0,full);
    while (!todo.empty()) {
        auto [k,s]=todo.top();
        todo.pop();
        if (d[s]!=k) continue;
        for (auto [take,put,a,b]:steps) {
            if ((s&(take|put))!=take) continue;
            int v=s^take^put,z=k+e*a+h*b;
            if (d[v]>z) {
                d[v]=z;
                todo.emplace(z,v);
            }
        }
    }
    return d;
}

vector<int> reduced(int n,const vector<Action> &cuts, const vector<Action> &moves,
                    int e,int h) {
    // Acyclic recursion by peg count, transport by the assignment formula.
    const int full=(1<<n)-1;
    vector<vector<int>> g(n,vector<int>(n,inf));
    for (int i=0;i<n;i++) g[i][i]=0;
    for (auto [take,put,a,b]:moves) {
        int &z=g[countr_zero(unsigned(take))][countr_zero(unsigned(put))];
        z=min(z,e*a+h*b);
    }
    for (int k=0;k<n;k++) for (int i=0;i<n;i++) for (int j=0;j<n;j++)
        g[i][j]=min(g[i][j],g[i][k]+g[k][j]);
    vector<int> d(full+1,inf);
    d[full]=0;
    vector<vector<int>> dp(full+1,vector<int>(full+1,inf));
    dp[0][0]=0;
    vector<vector<int>> layer(n+1);
    for (int i=0;i<=full;i++) layer[popcount(unsigned(i))].push_back(i);
    for (int k=1;k<=n;k++) for (int s:layer[k]) for (int t:layer[k]) {
        int i=countr_zero(unsigned(s));
        for (int u=t;u;u&=u-1) {
            int j=countr_zero(unsigned(u));
            dp[s][t]=min(dp[s][t],g[i][j]+dp[s^(1<<i)][t^(1<<j)]);
        }
    }
    for (int k=n;k>=1;k--) {
        vector<int> start=d;
        for (int s:layer[k]) if (start[s]<inf)
            for (int t:layer[k]) d[t]=min(d[t],start[s]+dp[s][t]);
        for (int s:layer[k]) if (d[s]<inf)
            for (auto [take,put,a,b]:cuts) if ((s&(take|put))==take) {
                int &z=d[s^take^put];
                z=min(z,d[s]+a*e+b*h);
            }
    }
    return d;
}

struct Board {
    int n,full;
    vector<int> adj;
    vector<Action> jumps;
    explicit Board(int n_,unsigned mask):n(n_),full((1<<n)-1),adj(n) {
        for (int i=0;i<n;i++) for (int j=0;j<i;j++,mask>>=1) if (mask&1) {
            adj[i]|=1<<j;
            adj[j]|=1<<i;
        }
        for (int i=0;i<n;i++) for (int j=0;j<n;j++) if (adj[i]>>j&1)
            for (int k=0;k<n;k++) if (k!=i && (adj[j]>>k&1))
                jumps.push_back({(1<<i)|(1<<j),1<<k,1,1});
    }
    int expand(int s) const {
        int t=s;
        for (int i=0;i<n;i++) if (s>>i&1) t|=adj[i];
        return t;
    }
    bool connected() const {
        int s=1;
        while (expand(s)!=s) s=expand(s);
        return s==full;
    }
    void check(int ports) const {
        vector<Action> steps=jumps,cuts=jumps,moves;
        // Read the four root events directly.
        for (int i=0;i<n;i++) if (ports>>i&1) {
            int x=1<<i;
            steps.push_back({0,x,0,0});
            steps.push_back({x,0,0,2});
            cuts.push_back({x,0,0,2});
            for (int j=0;j<n;j++) if (adj[i]>>j&1) {
                int y=1<<j;
                steps.push_back({x|y,0,2,0});
                steps.push_back({x,y,0,2});
                cuts.push_back({x|y,0,2,0});
                cuts.push_back({y,0,2,0});
                moves.push_back({x,y,0,2});
            }
        }
        int both=0;
        for (int i=0;i<n;i++) if ((ports>>i&1) && (adj[i]&ports)) both|=1<<i;
        for (int i=0;i<n;i++) if ((ports>>i&1) && (adj[i]&expand(both)&~ports))
            cuts.push_back({1<<i,0,3,1});
        vector<int> f(n+3,0);
        f[1]=1;
        for (int i=2;i<=n+2;i++) f[i]=f[i-1]+f[i-2];
        for (auto [x,y,a,b]:jumps) {
            for (int z=x;z;z&=z-1) {
                int v=z&-z,s=ports,t=both,r=0;
                while (!(s&v)) {
                    s=expand(s);
                    t=expand(t);
                    r++;
                }
                moves.push_back({x^v,y,f[r+1],f[r+1]+2*f[r]});
                if (r && (t&v)) moves.push_back({x^v,y,f[r+2],f[r+2]});
            }
        }
        for (auto [e,h]: {pair{0,1},pair{1,0},pair{1,1},pair{2,5},pair{7,3}}) {
            auto a=raw(full,steps,e,h);
            auto b=reduced(n,cuts,moves,e,h);
            assert(a==b);
        }
    }
};
}

int main() {
    for (int n=1;n<=6;n++) {
        int count=0;
        for (unsigned g=0;g<(1u<<(n*(n-1)/2));g++) {
            Board b(n,g);
            if (!b.connected()) continue;
            int last=n<=5?b.full:1;
            for (int p=1;p<=last;p++) {
                b.check(p);
                ++count;
            }
        }
        cout<<n<<" "<<count<<" "<<5LL*count*(1<<n)<<endl;
    }
}
