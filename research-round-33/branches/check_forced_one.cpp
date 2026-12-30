// ForcedOne.md. All labelled boards through order 7.  By relabelling we may
// occupy the first k vertices for each k; the other vertices are holes.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <numeric>
#include <utility>

#ifdef NDEBUG
#error "Assertions are required."
#endif

namespace {
using namespace std;
constexpr int limit=7;
using Mask=unsigned;
using Graph=array<Mask,limit>;
Graph adj;
array<int,1u<<limit> memo;
int n;
Mask all;

void add(Graph& g,int i,int j) {
    assert(0<=i && i<n && 0<=j && j<n && i!=j);
    g[i]|=1u<<j;
    g[j]|=1u<<i;
}
Mask neighbors(Mask s){
    Mask r=0;
    for(;s;s&=s-1) r|=adj[countr_zero(s)];
    return r;
}
bool connected(){
    Mask reached=1;
    for(;;){
        Mask next=reached|neighbors(reached);
        if(next==reached) return next==all;
        reached=next;
    }
}

// A direct search. Each jump reduces the number of pegs by one.
bool can_keep_two(Mask s){
    int& ans=memo[s];
    if(ans>=0) return ans!=0;
    bool moved=false;
    for(Mask b=s;b;b&=b-1){
        Mask nb=adj[countr_zero(b)];
        for(Mask a=nb&s;a;a&=a-1) for(Mask c=nb&~s;c;c&=c-1){
            moved=true;
            Mask next=s^(a&-a)^(b&-b)^(c&-c);
            if(can_keep_two(next)){
                ans=1;
                return true;
            }
        }
    }
    ans=!moved && popcount(s)>=2;
    return ans!=0;
}

bool exception(int k){
    if(k+1!=n || (k!=4 && k!=5)) return false;
    array<int,limit> perm{};
    iota(perm.begin(),perm.end(),0);
    do{
        int a=perm[0],b=perm[1],c=perm[2],d=perm[3],x=k;
        Graph g{};
        if(k==4){
            add(g,a,b); add(g,b,c); add(g,b,x); add(g,x,d);
            if(adj==g) return true;
            add(g,a,c);
            if(adj==g) return true;
            add(g,b,d);
            if(adj==g) return true;
        }else{
            int e=perm[4];
            add(g,d,x); add(g,x,b); add(g,b,a); add(g,a,c); add(g,c,e);
            if(adj==g) return true;
            add(g,a,e);
            if(adj==g) return true;
        }
    }while(next_permutation(perm.begin(),perm.begin()+k));
    return false;
}

bool forced(int k,bool complete){
    if(complete || k==1) return true;
    if(k==2) return adj[0]&2u;
    if(k==3){
        bool edge=false;
        for(int i=0;i<3;i++) for(int j=i+1;j<3;j++) if(adj[i]&(1u<<j)){
            edge=true;
            if((adj[i]|adj[j]) & ~7u & ~adj[3-i-j]) return false;
        }
        return edge;
    }
    if(k==4){
        for(int i=0;i<4;i++) if(popcount(adj[i]&15u)!=1) return exception(k);
        Mask first=(adj[0]&15u)|1u;
        Mask a=neighbors(first)&~15u;
        Mask b=neighbors(15u^first)&~15u;
        if(a&b) return false;
        for(;a;a&=a-1) if(b&~adj[countr_zero(a)]) return false;
        return true;
    }
    return exception(k);
}
}

int main(){
    for(n=2;n<=limit;n++){
        all=(1u<<n)-1;
        array<pair<int,int>,limit*(limit-1)/2> edges{};
        int count=0;
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) edges[count++]={i,j};
        Mask universe=1u<<count;
        int boards=0;
        array<int,limit> cases{};
        for(Mask m=0;m<universe;m++){
            adj.fill(0);
            for(Mask t=m;t;t&=t-1){
                auto [i,j]=edges[countr_zero(t)];
                add(adj,i,j);
            }
            if(!connected()) continue;
            boards++;
            memo.fill(-1);
            bool complete=m+1==universe;
            for(int k=1;k<n;k++){
                bool one=forced(k,complete);
                assert(one!=can_keep_two((1u<<k)-1));
                cases[k]+=one && !complete;
            }
        }
        cout<<n<<" "<<boards;
        for(int k=1;k<n;k++) cout<<" "<<cases[k];
        cout<<"\n";
    }
}
