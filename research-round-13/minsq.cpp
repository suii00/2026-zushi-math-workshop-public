// For each n and x (= number of 1s), compute M(x,n) = min number of distinct abelian-square factors
// over binary words of length n with x ones; also record whether a minimiser with exactly floor(n/4)
// squares has a nontrivial (non-unary) abelian square.
#include <cstdio>
#include <cstdlib>
#include <climits>
#include <vector>
#include <algorithm>
using namespace std;
int main(int argc,char**argv){
  int N0=atoi(argv[1]),N1=atoi(argv[2]);
  for(int n=N0;n<=N1;n++){
    vector<int> M(n+1,INT_MAX); vector<unsigned> arg(n+1,0);
    long cnt4=0; unsigned ex4=0; // words with exactly floor(n/4) squares containing a nontrivial one
    vector<unsigned long long> seen; seen.reserve(512);
    for(unsigned w=0;w<(1u<<n);w++){
      if(w&1) continue; // complement symmetry: first letter 0 ... (bit0 = first letter)
      int pre[40]; pre[0]=0; for(int i=0;i<n;i++) pre[i+1]=pre[i]+((w>>i)&1);
      seen.clear(); bool nontriv=false;
      for(int p=1;2*p<=n;p++) for(int i=0;i+2*p<=n;i++){
        int a=pre[i+p]-pre[i], b=pre[i+2*p]-pre[i+p];
        if(a==b){ unsigned long long key=((unsigned long long)(2*p)<<32)|((w>>i)&((2*p==32)?0xffffffffu:((1u<<(2*p))-1)));
          seen.push_back(key); if(a!=0&&a!=p) nontriv=true; }
      }
      sort(seen.begin(),seen.end()); int c=unique(seen.begin(),seen.end())-seen.begin();
      int x=pre[n];
      if(c<M[x]){M[x]=c;arg[x]=w;}
      if(c==n/4&&nontriv){cnt4++; if(!ex4) ex4=w;}
      if(c<n/4){printf("COUNTEREXAMPLE Conj1 n=%d w=%u c=%d\n",n,w,c);}
    }
    printf("n=%d floor(n/4)=%d  exact-with-nontrivial=%ld",n,n/4,cnt4);
    if(cnt4){printf(" e.g. ");for(int i=0;i<n;i++)putchar('0'+((ex4>>i)&1));}
    printf("\n  M(x,n):");
    for(int x=0;x<=n;x++){ int m=min(M[x],M[n-x]); int f=(x+2)/4+(n-x+2)/4; printf(" %d:%d%s",x,m,(x>3&&x<n-3&&m!=f)?(m<f?"<!":">"):""); }
    printf("\n"); fflush(stdout);
  }
}
