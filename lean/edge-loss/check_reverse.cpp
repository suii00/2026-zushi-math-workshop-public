// Check all connected graphs through order eight after sorting the
// degree sequence. Ties can cause repeated isomorphism types.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <stdexcept>
using namespace std;

using Graph = array<unsigned, 12>;

struct Search {
    Graph adj{};
    unsigned common;
    int best;
    array<bool,4096> seen;
    void play(unsigned p){
        if(seen[p]) return;
        seen[p]=true;
        int r=popcount(p);
        if(r<best) return;
        bool stop=true;
        for(unsigned m=p;m;m&=m-1){
            unsigned b=m&-m, q=adj[countr_zero(b)];
            if(!(q&p)||!(q&~p)) continue;
            stop=false;
            if(r==best) return;
            for(unsigned s=q&p;s;s&=s-1)
                for(unsigned t=q&~p;t;t&=t-1)play(p^b^(s&-s)^(t&-t));
        }
        if(!stop)return;
        if(r>best){common=p;best=r;}
        else if(r==best)common&=p;
    }
    int run(Graph g,int n){
        adj=g;
        unsigned all=(1u<<n)-1;
        fill_n(seen.begin(),all+1,false);
        best=0;common=all;
        for(int i=0;i<n;i++)play(all^(1u<<i));
        return best;
    }
};

void require(bool ok){
    if(!ok)throw runtime_error("failed");
}

struct Check {
    int n;
    Graph a{};
    Search old_board{},new_board{};
    long long connected=0,critical=0;
    int largest=0;
    void visit(){
        unsigned z=1;
        for(unsigned todo=1;todo;){
            unsigned b=todo&-todo;todo-=b;
            unsigned fresh=a[countr_zero(b)]&~z;
            todo|=fresh;z|=fresh;
        }
        if(z+1!=(1u<<n))return;
        ++connected;
        int f=old_board.run(a,n);
        // If any optimal terminal misses an endpoint it stays
        // terminal after adding that edge.
        for(unsigned m=old_board.common;m;m&=m-1){
            unsigned i=m&-m;
            for(unsigned t=m-i;t;t&=t-1){
                unsigned j=t&-t;
                ++critical;
                Graph g=a;
                g[countr_zero(i)]|=j;g[countr_zero(j)]|=i;
                largest=max(largest,f-new_board.run(g,n));
            }
        }
    }
    void generate(int i,int min_degree){
        if(i==n){visit();return;}
        // Choose all neighbours with index greater than i.
        for(unsigned m=0;m<(1u<<(n-i-1));m++){
            if(popcount(a[i])+popcount(m)<min_degree)continue;
            a[i]|=m<<(i+1);
            int d=popcount(a[i]);
            bool ok=true;
            for(int j=i+1;j<n;j++){
                if(a[i]>>j&1)a[j]|=1u<<i;
                if(popcount(a[j])+n-i-2<d)ok=false;
            }
            if(ok)generate(i+1,d);
            for(int j=i+1;j<n;j++)a[j]&=~(1u<<i);
            a[i]&=(1u<<i)-1;
        }
    }
};

int main(){
    for(int n=2;n<=8;n++){
        Check c{n};
        c.generate(0,1);
        require(c.connected>0&&c.largest<=1);
        cout<<n<<" "<<c.connected<<" "<<c.critical<<" "<<c.largest<<endl;
    }
    for(int a=1;a<=4;a++)for(int b=1;b<=5-a;b++){
        Graph g{};
        auto edge=[&](int i,int j){g[i]|=1u<<j;g[j]|=1u<<i;};
        int n=7+a+b;
        for(int i=0;i<4;i++)edge(i,i+1);
        edge(0,5);edge(0,6);
        for(int i=7;i<n;i++)edge(i,i<7+a?0:1);
        Search s;
        require(s.run(g,n)==n-3);
        edge(5,6);
        require(s.run(g,n)==n-5);
    }
    cout<<"family 10"<<endl;
}
