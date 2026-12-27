// Blowup.md. Reachability from each initial hole by counting each
// independent class, never using the spanning-tree schedule.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <queue>
#include <vector>
using namespace std;
namespace {
using Vec=array<int,12>;
struct Board {
    int n,full;
    Vec adj{};
    explicit Board(int m,int edges):n(m),full((1<<m)-1){
        for(int i=0;i<m;i++)for(int j=0;j<i;j++,edges>>=1)if(edges&1){
            adj[i]|=1<<j;adj[j]|=1<<i;
        }
    }
    int hood(int m)const{
        int r=0;
        for(int u=m;u;u&=u-1)r|=adj[countr_zero(unsigned(u))];
        return r;
    }
    bool connected()const{
        int r=1;
        while(int s=hood(r)&~r)r|=s;
        return r==full;
    }
    // Build one spanning forest in the edges meeting the target.
    Vec need(int I,bool close)const{
        Vec part{},d{};
        for(int i=0;i<n;++i)part[i]=i;
        for(int i=0;i<n;++i)if(I>>i&1){
            for(int j=0;j<n;++j)if((adj[i]>>j&1)&&part[i]!=part[j]){
                int z=part[j];
                for(int& t:part)if(t==z)t=part[i];
                ++d[j];
            }
        }
        for(int j=0;j<n;++j)if(I>>j&1)d[j]=2;
        else {
            assert(d[j]>0);
            if(close)++d[j];
        }
        return d;
    }
    // Enumerate ALL reachable boards by reversing one jump at a time.
    // A reverse jump enters classes i,j and leaves k.
    int test(int I,bool close,Vec sizes,bool expected)const{
        Vec stride{};
        int states=1,outer=0;
        for(int i=0;i<n;i++){
            stride[i]=states;states*=1+sizes[i];
            if(!(I>>i&1))outer+=sizes[i];
        }
        if(!close && outer<2)return -1;
        vector<array<int,4>> jumps;
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(adj[i]>>j&1)
            for(int k=0;k<n;++k)if(adj[j]>>k&1)
                jumps.push_back({i,j,k,stride[i]+stride[j]-stride[k]});
        vector<bool> seen(states);
        queue<int> q;
        auto put=[&](int m){if(!seen[m]){q.push(m);seen[m]=true;}};
        int goal=0;
        for(int i=0;i<n;i++)if(I>>i&1)goal+=sizes[i]*stride[i];
        if(close)put(goal);
        else for(int i=0;i<n;i++)if(I>>i&1)put(goal-stride[i]);
        while(!q.empty()){
            int m=q.front();q.pop();
            Vec pos{};
            for(int i=0;i<n;i++)pos[i]=m/stride[i]%(sizes[i]+1);
            for(auto [i,j,k,d]:jumps)
                if(pos[k]&&pos[j]<sizes[j]&&pos[i]<sizes[i])put(m+d);
        }
        int good=0;
        for(int i=0;i<n;i++){
            bool ok=seen[states-1-stride[i]];
            if(expected)assert(ok);
            good+=int(ok)<<i;
        }
        return good;
    }
};
}
int main(){
    for(int n=2;n<=5;++n){
        int ct=0,edge=0,side=0,thin=0;
        for(int e=0;e<(1<<(n*(n-1)/2));e++){
            Board g(n,e);
            if(!g.connected())continue;
            ++ct;
            for(int I=1;I<g.full;I++)if(g.hood(I)==(g.full^I)){
                int O=g.full^I;
                bool close=(g.hood(O)&O)!=0;
                auto d=g.need(I,close);
                if(g.test(I,close,d,true)>=0){
                    ++(close?edge:side);
                    if(find(d.begin(),d.begin()+n,1)!=d.begin()+n)++thin;
                }
                for(int i=0;i<n;i++)d[i]+=1+(i%2);
                assert(g.test(I,close,d,true)==g.full);
            }
        }
        cout<<n<<" "<<ct<<" "<<side<<" "<<edge<<" "<<thin<<"\n";
    }
    for(int d:{1,2}){
        Board g(2+4*d,1);
        Vec sizes{d,d};
        int I=0;
        for(int j=0;j<2*d;j++){
            int x=2+2*j,y=x+1,h=j/d;
            I|=1<<x;
            sizes[x]=d+3;sizes[y]=2;
            g.adj[x]|=(1<<y)|(1<<h);
            g.adj[y]|=1<<x;
            g.adj[h]|=1<<x;
        }
        assert(g.connected() && !g.test(I,true,sizes,false));
        ++sizes[0];++sizes[1];
        int mask=g.test(I,true,sizes,true);
        cout<<"two centres "<<d<<" "<<0<<" "<<mask<<"\n";
    }
    // E(0,1),E(1,2),E(2,3). Independent classes at 0 and 3.
    Board path(4,1+4+32);
    for(int k:{1,2})cout<<"path "<<k<<" "<<path.test(9,true,{5,k,k,5},false)<<"\n";
}
