// Direct (no symmetry) fool's solitaire number of G(m,n) with/without edge ab, by exhaustive search
// over all peg configurations reachable from single-hole starts. usage: fs_direct m n withEdge
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
int main(int argc,char**argv){int m=atoi(argv[1]),n=atoi(argv[2]),withE=atoi(argv[3]);
  int N=3+2*m+2*m*n; if(N>28){puts("too big");return 1;}
  vector<unsigned> adj(N,0); auto add=[&](int x,int y){adj[x]|=1u<<y;adj[y]|=1u<<x;};
  // 0=a,1=b,2=d
  add(0,2);add(1,2); if(withE)add(0,1); int id=3;
  for(int sd=0;sd<2;sd++)for(int i=0;i<m;i++){int u=id++;add(sd,u);for(int j=0;j<n;j++)add(u,id++);}
  unsigned full=(N==32)?~0u:((1u<<N)-1); vector<bool> vis(1u<<N,false); vector<unsigned> st; int best=0;
  for(int h=0;h<N;h++){unsigned s=full^(1u<<h);vis[s]=true;st.push_back(s);}
  size_t cnt=0;
  while(!st.empty()){unsigned s=st.back();st.pop_back();cnt++;bool moved=false;
    unsigned xs=s; while(xs){int x=__builtin_ctz(xs);xs&=xs-1;unsigned ys=adj[x]&s;while(ys){int y=__builtin_ctz(ys);ys&=ys-1;unsigned zs=adj[y]&~s&full;while(zs){int z=__builtin_ctz(zs);zs&=zs-1;moved=true;unsigned t=s^(1u<<x)^(1u<<y)^(1u<<z);if(!vis[t]){vis[t]=true;st.push_back(t);}}}}
    if(!moved)best=max(best,__builtin_popcount(s));}
  printf("direct m=%d n=%d edge_ab=%d N=%d F=%d states=%zu\n",m,n,withE,N,best,cnt);}
