// 問題13　指定根 22〜24 点の一部を必須・可能辺の二分で照合する。
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
#ifdef NDEBUG
#error Assertions are required
#endif
using namespace std;
namespace {
using Set=uint32_t;
#ifndef SAMPLE_SIZE
#define SAMPLE_SIZE 22
#endif
constexpr int n=SAMPLE_SIZE;
static_assert(n>=22 && n<=24);
constexpr Set bit(int u){return Set(1)<<u;}
constexpr Set full=bit(n)-1;
struct Graph {
    array<Set,n> a{};
    void toggle(int u,int v){a[u]^=bit(v);a[v]^=bit(u);}
    int degree(Set p,int i) const {return popcount(a[i]&p);}
};
using Count=uint64_t;
Count labels=0,calls=0,states=0,cuts=0,pruned=0,certificates=0,trees=0;
int height=0;
array<Count,1<<n> seen{};
vector<Set> moves[n];
Set chosen;
vector<Set> witnessed;
bool first_gap(const Graph& g,const Graph& up,Set p,Set i,int k,Set& gap){
    // 既知の終点 z で、i の外との辺が z の内部になければ十分。
    if(!k){
        ++labels;assert(labels);
        for(Set z:witnessed){
            Set r=z&~i;
            for(;r;r&=r-1)if(up.a[countr_zero(r)]&z)break;
            if(!r)return false;
        }
        gap=i;return true;
    }
    while(popcount(p)>=k){
        int v=static_cast<int>(bit_width(p))-1;p^=bit(v);
        if(first_gap(g,up,p&~g.a[v],i|bit(v),k-1,gap))return true;
    }
    return false;
}
int minimum;
// 先に着地する穴を選ぶ。最初の呼び出しで決めた下限を割らない。
bool walk(const Graph& g,const Graph& up,Set p,int limit){
    if(seen[p]==calls)return false;
    seen[p]=calls;
    ++states;assert(states);
    Set neigh=0;int bad=0;
    for(Set r=p;r;r&=r-1){
        int v=countr_zero(r);neigh|=g.a[v];bad+=up.degree(p,v);
    }
    if(!(neigh&p)){
        if(bad<minimum){chosen=p;minimum=bad;}
        if(!bad)witnessed.push_back(p);
        return !bad;
    }
    if(popcount(p)==limit)return false;
    for(Set h=neigh&~p;h;h&=h-1){
        int i=countr_zero(h);
        for(Set take:moves[i])
           if((p&take)==take&&walk(g,up,p^take^bit(i),limit))return true;
    }
    return false;
}
void verify(Graph g,Graph up,int a,int depth){
    ++calls;assert(calls);height=max(height,depth);
    witnessed.clear();Set goal=0;
    for(int h=0;h<n;h++){
        moves[h].clear();
        for(Set z=g.a[h];z;z&=z-1){
            int v=countr_zero(z);
            for(Set x=g.a[v]&~bit(h);x;x&=x-1)
               moves[h].push_back(bit(v)|bit(countr_zero(x)));
        }
    }
    // 目的に使える独立集合を明示的に一つ選ぶ。終点の登録はこの区間だけ。
    while(first_gap(g,up,full,0,a,goal)){
        ++calls;assert(calls);
        minimum=n*n;chosen=0;
        Graph top=up;
        for(Set r=goal;r;r&=r-1)top.a[countr_zero(r)]&=~goal;
        bool found=false;
        for(Set r=g.a[0];r;r&=r-1)
            if(walk(g,top,full^1^bit(countr_zero(r)),a-5)){found=true;break;}
        if(found)continue;
        ++calls;assert(calls); // U と D で必要な最終駒数が異なる。
        if(walk(g,top,full^1,a-4))continue;
        // 同時には処理できない完成形を、候補の一辺だけで二分する。
        assert(chosen && 0<minimum && minimum<n*n);
        for(Set r=chosen;r;r&=r-1){
            int v=countr_zero(r);
            if(Set t=top.a[v]&chosen){
                int w=countr_zero(t);
                assert(!(g.a[v]&bit(w)));
                ++cuts;assert(cuts);
                Graph lo=g;lo.toggle(v,w);
                verify(lo,up,a,depth+1);
                up.toggle(v,w);
                verify(g,up,a,depth+1);
                return;
            }
        }
        assert(false);
    }
    if(witnessed.empty()){++pruned;assert(pruned);}
    else{++certificates;assert(certificates);}
}
// forests[v][k] は合計 v 点、各木 k 点以下の根付き森の数。
Count forests[n][n];
Count comb(Count a,int b) {
    Count c=1;
    for(int i=1;i<=b;i++){
        if(a<Count(i))return 0;
        assert(c<=numeric_limits<Count>::max()/(a-i+1));
        c=c*(a-i+1)/i;
    }
    return c;
}
Count ways(int k,int r){return comb(forests[k-1][k-1]+r-1,r);}
int pos;
Graph base,top;
void tree(int count,Count rank,Set path,int parent){
    int root=pos++;
    assert(root<n && rank<forests[count-1][count-1]);
    if(root)base.toggle(root,parent);
    for(Set s=path;s;s&=s-1)top.toggle(root,countr_zero(s));
    int v=count-1;
    for(int k=v;k>0;k--){
        for(int r=0;r*k<=v;r++){
            Count rest=forests[v-r*k][k-1];
            if(!rest)continue;
            Count block=ways(k,r)*rest;
            if(rank>=block){rank-=block;continue;}
            Count index=rank/rest;rank%=rest;
            Count end=forests[k-1][k-1]+r-1;
            for(int i=r;i>0;i--){
                // 最大の x で C(x,i) <= index。子の番号は x-(i-1)。
                Count lo=i-1,hi=end;
                while(hi>lo+1){
                    Count x=(lo+hi)/2;
                    if(comb(x,i)<=index)lo=x;else hi=x;
                }
                index-=comb(lo,i);
                tree(k,lo+1-i,path|bit(root),root);
                end=lo;
            }
            assert(index==0);
            v-=r*k;
            break;
        }
    }
    assert(!v&&!rank);
}
}
int main(){
    forests[0][0]=1;
    for(int k=1;k<n;k++)for(int v=0;v<n;v++)for(int r=0;r*k<=v;r++){
        Count rest=forests[v-r*k][k-1];
        if(!rest)continue;
        assert(ways(k,r)<=(numeric_limits<Count>::max()-forests[v][k])/rest);
        forests[v][k]+=ways(k,r)*rest;
    }
    Count total=forests[n-1][n-1];
    constexpr Count expected=n==22 ? 97055181 : n==23 ? 268282855 : 743724984;
    assert(total==expected);
    constexpr Count step=n==24 ? 65536 : 16384;
    for(Count rank=0;rank<total;rank+=step){
        pos=0;base={};top={};
        tree(n,rank,0,0);
        assert(pos==n);
        ++trees;
        if constexpr(n>=23)verify(base,top,14,0);
        verify(base,top,13,0);
        verify(base,top,12,0);
        if constexpr(n==24)verify(base,top,15,0);
    }
    assert(pruned+certificates==cuts+(n-20)*trees);
    cout<<total<<" "<<trees<<" "<<pruned<<" "<<certificates<<" "
        <<cuts<<" "<<height<<" "<<labels<<" "<<states<<endl;
}
