// Enumerate all connected graphs on n vertices up to isomorphism (canonical form by brute-force over
// permutations for n<=7), compute fool's solitaire number F(G) (max pegs in a terminal state, over all
// single-hole starts), and for each non-bridge edge e compare F(G) and F(G-e).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <map>
#include <set>
#include <numeric>
#include <cstring>
using namespace std;
int n; 
static int Fsol(const vector<unsigned>& adj){
  int full=(1<<n)-1; static vector<char> vis; vis.assign(1<<n,0);
  vector<int> st; int best=0;
  for(int h=0;h<n;h++){int s=full^(1<<h); if(!vis[s]){vis[s]=1;st.push_back(s);}}
  while(!st.empty()){int s=st.back();st.pop_back(); bool moved=false;
    for(int x=0;x<n;x++) if(s>>x&1){ unsigned ys=adj[x]&s; while(ys){int y=__builtin_ctz(ys);ys&=ys-1; unsigned zs=adj[y]&~s&full&~(1u<<x); while(zs){int z=__builtin_ctz(zs);zs&=zs-1; moved=true; int t=s^(1<<x)^(1<<y)^(1<<z); if(!vis[t]){vis[t]=1;st.push_back(t);} } } }
    if(!moved) best=max(best,__builtin_popcount(s)); }
  return best;
}
static bool conn(const vector<unsigned>& adj){unsigned seen=1,fr=1;while(fr){int v=__builtin_ctz(fr);fr&=fr-1;unsigned nw=adj[v]&~seen;seen|=nw;fr|=nw;}return seen==(1u<<n)-1;}
static int alpha(const vector<unsigned>& adj){int b=0;for(int s=0;s<(1<<n);s++){bool ok=true;for(int v=0;v<n&&ok;v++)if(s>>v&1)if(adj[v]&s)ok=false;if(ok)b=max(b,__builtin_popcount(s));}return b;}
int main(int argc,char**argv){ n=atoi(argv[1]);
  vector<pair<int,int>> E; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)E.push_back({i,j}); int m=E.size();
  vector<vector<int>> perms; vector<int> p(n); iota(p.begin(),p.end(),0); do perms.push_back(p); while(next_permutation(p.begin(),p.end()));
  vector<int> eid(n*n); for(int k=0;k<m;k++){eid[E[k].first*n+E[k].second]=k;eid[E[k].second*n+E[k].first]=k;}
  // edge permutation tables
  vector<char> done(1u<<m,0); int bestUp=0,bestDown=0; long cnt=0;
  vector<unsigned long> exUp,exDown;
  for(unsigned g=0;g<(1u<<m);g++){ if(done[g])continue;
    // mark orbit
    for(auto&q:perms){unsigned h=0;for(int k=0;k<m;k++)if(g>>k&1)h|=1u<<eid[q[E[k].first]*n+q[E[k].second]];done[h]=1;}
    vector<unsigned> adj(n,0);for(int k=0;k<m;k++)if(g>>k&1){adj[E[k].first]|=1u<<E[k].second;adj[E[k].second]|=1u<<E[k].first;}
    if(!conn(adj))continue; cnt++; int F=Fsol(adj);
    for(int k=0;k<m;k++)if(g>>k&1){vector<unsigned> a2=adj;a2[E[k].first]&=~(1u<<E[k].second);a2[E[k].second]&=~(1u<<E[k].first);
      if(!conn(a2))continue;int F2=Fsol(a2);
      int d=F2-F; // deletion change
      if(d>bestUp){bestUp=d;exUp.clear();} if(d==bestUp&&exUp.size()<6){exUp.push_back(g);exUp.push_back(k);}
      if(-d>bestDown){bestDown=-d;exDown.clear();} if(-d==bestDown&&exDown.size()<6){exDown.push_back(g);exDown.push_back(k);}
    }
  }
  auto show=[&](vector<unsigned long>&ex){for(size_t i=0;i<ex.size();i+=2){unsigned g=ex[i];int k=ex[i+1];vector<unsigned> adj(n,0);printf("   edges:");for(int j=0;j<m;j++)if(g>>j&1){printf(" %d%d",E[j].first,E[j].second);adj[E[j].first]|=1u<<E[j].second;adj[E[j].second]|=1u<<E[j].first;}
    vector<unsigned> a2=adj;a2[E[k].first]&=~(1u<<E[k].second);a2[E[k].second]&=~(1u<<E[k].first);
    printf("  del %d%d  F=%d a=%d  F'=%d a'=%d\n",E[k].first,E[k].second,Fsol(adj),alpha(adj),Fsol(a2),alpha(a2));}};
  printf("n=%d connected graphs=%ld  max F(G-e)-F(G)=%d  max F(G)-F(G-e)=%d\n",n,cnt,bestUp,bestDown);
  printf(" deletion increases most:\n");show(exUp);printf(" deletion decreases most:\n");show(exDown);
}
