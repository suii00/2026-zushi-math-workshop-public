// Exact fool's solitaire number for the family G(m,n) and G(m,n)-ab, using cluster symmetry.
// Vertices: hubs a,b,d (triangle a,b,d in G; in G-ab the edge ab is absent),
// a has m children u_i, b has m children w_j, every u_i / w_j has n pendant leaves.
// A cluster is (p,l): p = peg on u (0/1), l = number of pegged leaves (0..n).
// State: hub bits + multiset of cluster types on each side. usage: fs_family m n withEdge(0/1)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <unordered_set>
using namespace std;
int m,n,T; bool withE;
struct S{ int h[3]; int c[2][16]; }; // h: a,b,d ; c[side][type], type = p*(n+1)+l
static uint64_t enc(const S&s){ uint64_t k=s.h[0]|(s.h[1]<<1)|(s.h[2]<<2); int sh=3; for(int sd=0;sd<2;sd++)for(int t=0;t<T;t++){k|=(uint64_t)s.c[sd][t]<<sh;sh+=5;} return k; }
static S dec(uint64_t k){ S s; s.h[0]=k&1;s.h[1]=k>>1&1;s.h[2]=k>>2&1; int sh=3; for(int sd=0;sd<2;sd++)for(int t=0;t<T;t++){s.c[sd][t]=k>>sh&31;sh+=5;} return s; }
int main(int argc,char**argv){ m=atoi(argv[1]);n=atoi(argv[2]);withE=atoi(argv[3]); T=2*(n+1);
  if(2*T*5+3>64||m>31){puts("too big");return 1;}
  unordered_set<uint64_t> vis; vector<uint64_t> st; int best=0; uint64_t bestS=0;
  auto push=[&](const S&s){uint64_t k=enc(s); if(vis.insert(k).second) st.push_back(k);};
  // initial states: single hole
  { S f; f.h[0]=f.h[1]=f.h[2]=1; for(int sd=0;sd<2;sd++){for(int t=0;t<T;t++)f.c[sd][t]=0; f.c[sd][(n+1)+n]=m;}
    for(int i=0;i<3;i++){S s=f;s.h[i]=0;push(s);}
    for(int sd=0;sd<2;sd++){ S s=f; s.c[sd][(n+1)+n]--; s.c[sd][n]++; push(s); s=f; s.c[sd][(n+1)+n]--; s.c[sd][(n+1)+n-1]++; push(s);} }
  while(!st.empty()){ uint64_t k=st.back(); st.pop_back(); S s=dec(k); bool moved=false;
    auto go=[&](const S&t){moved=true;push(t);};
    for(int sd=0;sd<2;sd++){ int hub=sd, oth=1-sd;
      for(int l=0;l<=n;l++){ int t1=(n+1)+l; if(!s.c[sd][t1]) continue; // cluster with u pegged, l leaves
        // 1: leaf over u into leaf (needs l>=1, l<n)
        if(l>=1&&l<n){S t=s;t.c[sd][t1]--;t.c[sd][l]++;go(t);}
        // 2a: leaf over u into hub (hub empty)
        if(l>=1&&!s.h[hub]){S t=s;t.c[sd][t1]--;t.c[sd][l-1]++;t.h[hub]=1;go(t);}
        // 2b: hub over u into leaf (hub pegged, l<n)
        if(l<n&&s.h[hub]){S t=s;t.c[sd][t1]--;t.c[sd][l+1]++;t.h[hub]=0;go(t);}
        if(s.h[hub]){
          // 3: u over hub into u' (u' empty, any leaf count l2)
          for(int l2=0;l2<=n;l2++) if(s.c[sd][l2]){S t=s;t.c[sd][t1]--;t.c[sd][l]++;t.c[sd][l2]--;t.c[sd][(n+1)+l2]++;t.h[hub]=0;go(t);}
          // 4a: u over hub into d
          if(!s.h[2]){S t=s;t.c[sd][t1]--;t.c[sd][l]++;t.h[hub]=0;t.h[2]=1;go(t);}
          // with edge ab: u over hub into other hub
          if(withE&&!s.h[oth]){S t=s;t.c[sd][t1]--;t.c[sd][l]++;t.h[hub]=0;t.h[oth]=1;go(t);}
        }
      }
      // moves landing on an empty u of this side over hub: from d (4b), from other hub (with edge)
      if(s.h[hub]) for(int l2=0;l2<=n;l2++) if(s.c[sd][l2]){
        if(s.h[2]){S t=s;t.c[sd][l2]--;t.c[sd][(n+1)+l2]++;t.h[hub]=0;t.h[2]=0;go(t);}
        if(withE&&s.h[oth]){S t=s;t.c[sd][l2]--;t.c[sd][(n+1)+l2]++;t.h[hub]=0;t.h[oth]=0;go(t);}
      }
      // hub over u into ... only leaf (2b) handled. hub over d into other hub (5)
      if(s.h[hub]&&s.h[2]&&!s.h[oth]){S t=s;t.h[hub]=0;t.h[2]=0;t.h[oth]=1;go(t);}
      if(withE){
        // hub over other hub into d ; d over hub into other hub ; hub over other hub into empty w (handled above as landing from other hub) 
        if(s.h[hub]&&s.h[oth]&&!s.h[2]){S t=s;t.h[hub]=0;t.h[oth]=0;t.h[2]=1;go(t);}
        if(s.h[2]&&s.h[hub]&&!s.h[oth]){S t=s;t.h[2]=0;t.h[hub]=0;t.h[oth]=1;go(t);}
      }
    }
    if(!moved){ int c=s.h[0]+s.h[1]+s.h[2]; for(int sd=0;sd<2;sd++)for(int t=0;t<T;t++)c+=s.c[sd][t]*((t/(n+1))+(t%(n+1))); if(c>best){best=c;bestS=k;} }
  }
  int alpha=2*m*n+(withE?1:2);
  printf("m=%d n=%d edge_ab=%d  F=%d  alpha=%d  states=%zu\n",m,n,(int)withE,best,alpha,vis.size());
}
