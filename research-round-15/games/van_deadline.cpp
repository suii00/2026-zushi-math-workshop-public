// first[v] is the zero-based first position of v; a prefix of length N excludes position N.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>

int main() {
    const int last_n=5000000, stop=3*last_n;
    std::vector<int> previous(stop+1,-1), first(stop+1,-1);
    int value=0;
    for (int i=0;i<=stop;++i) {
        if (first[value]<0) first[value]=i;
        int next=previous[value]<0?0:i-previous[value];
        previous[value]=i;
        value=next;
    }
    int mex=0, worst_t=0, worst_n=1, worst_m=0;
    for(int n=1;n<=last_n;++n) {
        while(first[mex]>=0 && first[mex]<n) ++mex;
        if(n<2000001) continue;
        int t=first[mex];
        assert(t>=n && t<3*n);
        if(1LL*t*worst_n>1LL*worst_t*n) {
            worst_t=t; worst_n=n; worst_m=mex;
        }
    }
    std::cout<<"tested N=2000001.."<<last_n<<", largest t/N "<<worst_t<<"/"<<worst_n
             <<" at mex "<<worst_m<<", last mex "<<mex<<", arrival "<<first[mex]<<"\n";
}
