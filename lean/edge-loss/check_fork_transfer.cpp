// Replay a core opening when the new root is on a bifurcating branch.
// See ForkTransfer.md. t is the stem length, p and q are arm lengths.
// In the small cases we never need to refill vertex 0 after replay.

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
using namespace std;

namespace {
constexpr int top = 18;
struct Step {
    char code;
    int i=0,j=0,k=0;
};
int t,p,q,n,x,end_a;
bool use_d;
int adj[top+1], mask, phase;
vector<signed char> visited;
vector<Step> trace;
long long count_calls;

int alpha(){
    return max(t/2+(p+1)/2+(q+1)/2,(t+1)/2+p/2+q/2);
}

bool visit(int s,int left){
    if(left<0||visited[s]>=left)return false;
    visited[s]=static_cast<signed char>(left);
    ++count_calls;
    auto next=[&](int z,Step step,int fee=1){
        if(!visit(z,left-fee))return false;
        trace.push_back(step);
        return true;
    };
    if(!(s&phase)){
        if(!use_d){
            if(!(s&2)&&next(phase|(s^1)|end_a|2,{'u'},0))return true;
        }else if(s&2){
            if(x==1&&next(phase|(s^3)|end_a,{'d'},0))return true;
            for(int b=adj[1]&~s;b;b&=b-1){
                int j=countr_zero(unsigned(b));
                if(next(phase|(s^3)|end_a|(1<<j),{'d',j},0))return true;
            }
        }
    }
    // While the core is still full, vertex 0 cannot be used.
    int active=s&mask;
    if(!(s&phase))active&=~1;
    bool finished=true;
    for(int b=active;b;b&=b-1){
        int k=countr_zero(unsigned(b));
        int pairset=active&adj[k];
        if(pairset)finished=false;
        if(!k)continue;
        for(int a=pairset;a;a&=a-1){
            int i=countr_zero(unsigned(a));
            for(int h=adj[k]&~s&~1;h;h&=h-1){
                int j=countr_zero(unsigned(h));
                if(next(s^(1<<i)^(1<<k)^(1<<j),{'J',i,k,j}))return true;
            }
        }
    }
    if(finished&&(s&phase))return true;
    int r=1<<x;
    if(!(s&r))return next(s|r,{'C'},0);
    for(int b=adj[x];b;b&=b-1){
        int i=countr_zero(unsigned(b));
        if(!i&&(!(s&phase)||!(s&1)))continue;
        if(next(s^r^(1<<i),{s&(1<<i)?'U':'L',i}))return true;
    }
    return next(s^r,{'D'});
}

// Reconstruct the tree and replay in chronological order.
void check(int budget){
    int parent[top+1]={};
    for(int i=1;i<=n;i++) parent[i]=i==t+p+1?t:i-1;
    auto edge=[&](int i,int j){
        return i!=j&&((i&&parent[i]==j)||(j&&parent[j]==i));
    };
    bool done=false, occ[top+1];
    fill(occ,occ+n+1,true);
    for(auto it=trace.rbegin();it!=trace.rend();++it){
        auto [code,i,j,k]=*it;
        if(code=='d'||code=='u'){
            assert(!done&&occ[0]&&use_d==(code=='d'));
            if(use_d){
                assert(occ[1]);
                if(!i)assert(x==1);
                else{assert(edge(1,i)&&!occ[i]);occ[i]=true;}
                occ[1]=false;
            }else{assert(!occ[1]);occ[1]=true;}
            done=true;
            occ[0]=end_a;
            continue;
        }
        if(code=='C'){assert(!occ[x]);occ[x]=true;continue;}
        --budget;
        if(code=='J'){
            assert((i||done)&&j&&k&&i!=k&&edge(i,j)&&edge(j,k));
            assert(occ[i]&&occ[j]&&!occ[k]);
            occ[i]=occ[j]=false;
            occ[k]=true;
        }else{
            assert(occ[x]);occ[x]=false;
            if(code!='D'){
                assert((i||done)&&edge(x,i));
                if(code=='U'){assert(occ[i]);occ[i]=false;}
                else{assert(code=='L'&&i&&!occ[i]);occ[i]=true;}
            }
        }
    }
    assert(done&&budget>=0);
    for(int i=1;i<=n;i++)assert(!occ[i]||!occ[parent[i]]);
}

void run(){
    long long cases[4]{};
    for(n=3;n<=top;n++){
        phase=1<<(n+1);mask=phase-1;visited.resize(2*phase);
        for(t=1;t<=n-2;t++)for(p=1;2*p<=n-t;p++){
            q=n-t-p;
            fill(adj,adj+n+1,0);
            for(int line:{0,1,2}){
                int last=line?t:0;
                int start=line==0?1:line==1?t+1:t+p+1;
                int length=line==0?t:line==1?p:q;
                for(int j=start;j<start+length;j++){
                    adj[j]|=1<<last;adj[last]|=1<<j;
                    last=j;
                }
            }
            for(x=1;x<=n;x++)for(int k=0;k<4;k++){
                use_d=k<2;end_a=k%2;
                constexpr int target[4]={2,4,5,11},cap[4]={20,20,20,30};
                if(n+target[k]>=cap[k])continue;
                int budget=n-alpha()+(n+target[k])/5;
                fill(visited.begin(),visited.end(),-1);trace.clear();
                if(!visit(mask,budget)){
                    cerr<<"missing "<<t<<" "<<p<<" "<<q<<" "<<x<<" "<<k<<endl;
                    exit(1);
                }
                check(budget);++cases[k];
            }
        }
    }
    cout<<"D "<<cases[0]<<" "<<cases[1]<<" U "<<cases[2]<<" "<<cases[3]<<" calls "<<count_calls<<endl;
}
}
int main(){ run(); }
