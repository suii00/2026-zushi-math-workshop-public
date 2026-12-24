// Direct exhaustive fool's solitaire number for G(l_1..l_m ; l'_1..l'_m) with / without the edge ab.
// usage: fs_general m  l_1 ... l_m  l'_1 ... l'_m     (leaf counts of the branch vertices at a, then at b)
// Vertices: 0=a, 1=b, 2=d; a-d, b-d always; a-b only in G. Prints Fs(G), Fs(G-ab), L, and the proved bound.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
static int solve(int N,const vector<unsigned>&adj){
  unsigned full=(1u<<N)-1; vector<bool> vis(1u<<N,false); vector<unsigned> st; int best=0;
  for(int h=0;h<N;h++){unsigned s=full^(1u<<h);vis[s]=true;st.push_back(s);}
  while(!st.empty()){unsigned s=st.back();st.pop_back();bool moved=false;
    unsigned xs=s; while(xs){int x=__builtin_ctz(xs);xs&=xs-1;unsigned ys=adj[x]&s;while(ys){int y=__builtin_ctz(ys);ys&=ys-1;unsigned zs=adj[y]&~s&full;while(zs){int z=__builtin_ctz(zs);zs&=zs-1;moved=true;unsigned t=s^(1u<<x)^(1u<<y)^(1u<<z);if(!vis[t]){vis[t]=true;st.push_back(t);}}}}
    if(!moved)best=max(best,__builtin_popcount(s));}
  return best;}
int main(int argc,char**argv){int m=atoi(argv[1]); if(argc!=2+2*m){puts("bad args");return 1;}
  vector<int> l; int L=0; for(int i=0;i<2*m;i++){l.push_back(atoi(argv[2+i]));L+=l.back();}
  int N=3+2*m+L; if(N>28){puts("too big");return 1;}
  vector<unsigned> adj(N,0); auto add=[&](int x,int y){adj[x]|=1u<<y;adj[y]|=1u<<x;};
  add(0,2);add(1,2); int id=3; for(int i=0;i<2*m;i++){int u=id++;add(i<m?0:1,u);for(int j=0;j<l[i];j++)add(u,id++);}
  int FT=solve(N,adj); add(0,1); int FG=solve(N,adj);
  int num=24-2*m; int fl=(num>=0)?num/7:-((-num+6)/7);
  printf("m=%d leaves=",m);for(int x:l)printf("%d",x);
  printf(" N=%d L=%d  Fs(G)=%d (L+1=%d)  Fs(G-ab)=%d  bound L+floor((24-2m)/7)=%d  %s\n",N,L,FG,L+1,FT,L+fl,(FG==L+1&&FT<=L+fl)?"OK":"VIOLATION");}
