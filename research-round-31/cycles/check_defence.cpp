// Independent maximum matching and exact ordinary play for Defence.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error "Keep assert enabled."
#endif

namespace {
using Mask = unsigned;
using namespace std;
constexpr int limit = 6;
constexpr Mask width = 1u<<limit;
array<Mask,limit> adj;
array<int,width> best;
array<array<signed char,width>,width> need;

int unmatched(Mask p, Mask h) {
    if (!p) return 0;
    auto& a=need[p][h];
    if (a>=0) return a;
    Mask y=p&-p, q=p^y;
    int answer=1+unmatched(q,h);
    for (Mask z=adj[countr_zero(y)]&h; z; z&=z-1) {
        answer=min(answer,unmatched(q,h^(z&-z)));
    }
    a=static_cast<signed char>(answer);
    return answer;
}
void play(int n) {
    Mask full=(1u<<n)-1;
    for (auto& a:need) a.fill(-1);
    vector<pair<Mask,Mask>> jumps;
    for (int v=0;v<n;v++) {
        Mask y=1u<<v;
        for (Mask u=adj[v];u;u&=u-1)
            for (Mask w=adj[v];w;w&=w-1)
                if ((u&-u)!=(w&-w)) jumps.emplace_back((u&-u)|y,w&-w);
    }
    for (int k=0;k<n;k++) for (Mask p=0;p<full;p++) if (popcount(p)==k) {
        best[p]=-1;
        for (auto [gone,dest]:jumps) if ((p&gone)==gone && !(p&dest)) {
            best[p]=max(best[p],best[(p^gone)|dest]);
        }
        if (best[p]==-1) best[p]=k;
    }
}
long long boards=0,cases=0,tight=0;
void check(int n) {
    Mask full=(1u<<n)-1,s=1;
    for (int j=0;j<n;j++) for(int i=0;i<n;i++) if (s>>i&1) s|=adj[i];
    if (s!=full) return;
    ++boards;
    play(n);
    Mask leaves=0;
    for (int i=0;i<n;i++) if (popcount(adj[i])==1) leaves|=1u<<i;
    for (Mask I=0;I<=full;I++) {
        bool valid=true;
        for (int v=0;v<n;v++) if (((I>>v&1) && (I&adj[v])) ||
                                 popcount(I&leaves&adj[v])>1) valid=false;
        if (!valid) continue;
        for (Mask p=0;p<full;p++) {
            int loss=unmatched(p&~I,I&~p);
            int g=popcount(p&I)-loss;
            assert(best[p]>=g);
            ++cases;
            if (loss>0 && g==best[p]) ++tight;
        }
    }
}
}
int main() {
    for (int n=1;n<=limit;n++) {
        Mask count=1u<<(n*(n-1)/2);
        for (Mask e=0;e<count;e++) {
            adj.fill(0);
            int k=0;
            for (int i=0;i<n;i++) for (int j=i+1;j<n;j++) if (e>>(k++)&1) {
                adj[i]|=1u<<j;
                adj[j]|=1u<<i;
            }
            check(n);
        }
    }
    cout<<boards<<" "<<cases<<" "<<tight<<'\n';
    // 0,1 are leaves at 2, which is adjacent to 3. 4 is a leaf at 3.
    adj={4,4,11,20,8,0};
    play(5);
    assert(best[23]==1 && unmatched(4,0)==1);
}
