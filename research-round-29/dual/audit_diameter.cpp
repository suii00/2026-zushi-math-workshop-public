// Independent finite check. Count labelled connected graphs, retaining only
// their order, independence number, matching number, diameter and longest induced path.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <map>
#ifdef NDEBUG
#error Keep assertions enabled
#endif

int main() {
    using Key = std::array<int,3>;
    std::map<Key,std::array<unsigned,2>> values;
    int total=0;
    for (int n=1; n<=7; ++n) {
        const int all=(1<<n)-1;
        for (int code=0; code<(1<<(n*(n-1)/2)); ++code) {
            int d[7][7]{}, v=code;
            for (int i=0; i<n; ++i) for (int j=0; j<i; ++j,v>>=1)
                d[i][j]=d[j][i]=(v&1)?1:10;
            for (int k=0; k<n; ++k) for (int i=0; i<n; ++i) for (int j=0; j<n; ++j)
                d[i][j]=std::min(d[i][j],d[i][k]+d[k][j]);
            int diam=0;
            for (int i=0; i<n; ++i) for (int j=0; j<n; ++j)
                diam=std::max(diam,d[i][j]);
            if (diam==10) continue;
            ++total;
            // Independently record which subsets can be covered by disjoint edges.
            bool paired[128]{true};
            int lonely[7]{}, alpha=0, nu=0;
            for (int i=0; i<n; ++i) for (int j=0; j<n; ++j)
                if (d[i][j]>1) lonely[i]|=1<<j;
            int candidates[128]{all};
            for (int s=1; s<=all; ++s) {
                int h=std::countr_zero(unsigned(s)), r=s^(1<<h);
                int size=std::popcount(unsigned(s));
                if (candidates[r]>>h&1) {
                    alpha=std::max(alpha,size);
                    candidates[s]=candidates[r]&lonely[h];
                }
                if (size%2) continue;
                for (int t=r; t; t&=t-1)
                    if (d[h][std::countr_zero(unsigned(t))]==1 && paired[r^(t&-t)]) {
                        paired[s]=true;
                        nu=std::max(nu,size/2);
                        break;
                    }
            }
            int x=n-2*nu, y=n-alpha-nu, e=alpha-x;
            assert(x>=0 && y>=0 && e>=0);
            if (e==0) assert(x==1 && diam<=1);
            auto& lengths=values[{x,y,e}];
            lengths[0]|=1u<<diam;
            // A new endpoint is adjacent to the previous endpoint and
            // to none of its predecessors. The latter set only shrinks.
            int longest=diam;
            auto walk=[&](auto& self,int last,int free,int len)->void {
                if (len+std::popcount(unsigned(free))<=longest) return;
                for (int s=free & ~lonely[last]; s; s&=s-1) {
                    longest=std::max(longest,len+1);
                    self(self,std::countr_zero(unsigned(s)),free&lonely[last],len+1);
                }
            };
            for (int i=0; i<n; ++i) walk(walk,i,all^(1<<i),0);
            lengths[1]|=1u<<longest;
        }
    }
    int triples=0;
    for (int x=0; x<=7; ++x) for (int y=0; x+2*y<=7; ++y)
        for (int e=0; x+2*y+2*e<=7; ++e) {
            if (!e && x!=1) continue;
            ++triples;
            int bound=e ? (x ? 2*e+std::min({x,y,e+1}) : 2*e-1) : int(y!=0);
            int induced=e ? 2*e+std::min({2*x-1,y,e+1}) : int(y!=0);
            auto interval=[&](int last){
                int start=x+e==1 ? last : 2;
                return (1u<<(last+1))-(1u<<start);
            };
            auto it=values.find(Key{x,y,e});
            assert(it!=values.end());
            assert(it->second[0]==interval(bound) && it->second[1]==interval(induced));
        }
    assert(int(values.size())==triples);
    std::cout << "labelled connected " << total << " pairs of intervals " << triples << '\n';
}
