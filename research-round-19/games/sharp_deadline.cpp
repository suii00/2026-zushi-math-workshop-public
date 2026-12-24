// Test which fixed histograms certify the exact deadline forced by a plateau.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <tuple>
#include <vector>

int main() {
    const int limit=2000000;
    std::vector<int> a(3*limit), last(a.size(),-1), rank(a.size()), freq(a.size()), first(a.size(),-1);
    for (int t=0; t<(int)a.size(); ++t) {
        int x=a[t];
        if (first[x]<0) first[x]=t;
        rank[t]=freq[x]++;
        if (t+1<(int)a.size()) a[t+1]=last[x]<0 ? 0 : t-last[x];
        last[x]=t;
    }
    std::vector<std::pair<int,int>> records;
    std::vector<char> seen(a.size());
    int gap=0, at=0, value=0, num=0, den=1;
    for (int n=1; n<=limit; ++n) {
        seen[a[n-1]]=true;
        while (seen[gap]) ++gap;
        if (n<100 || (!records.empty() && gap==records.back().second)) continue;
        records.emplace_back(n,gap);
        assert(first[gap]>=n);
        if ((long long)(first[gap]+1)*den>(long long)num*n) {
            at=n; value=gap; num=first[gap]+1; den=n;
        }
    }
    auto g=std::gcd(num,den);
    num/=g; den/=g;
    std::cout<<"plateaus "<<records.size()<<" optimal prefix-length ratio "<<num<<'/'<<den
             <<" forced at prefix "<<at<<" for value "<<value<<" first index "<<first[value]<<'\n';
    for (int blocks : {1,2,4,8,16,32,64}) {
        std::vector<int> failed;
        int max_q=0;
        for (auto [n,d] : records) {
            int end=(long long)n*num/den;
            assert(first[d]<end && end<=(int)a.size());
            bool pass=false;
            for (int q=1; q<=1024; q*=2) {
                std::vector<long long> scores(q*blocks);
                for (int t=std::max(n-1,d); t<end-1; ++t) {
                    if (a[t]!=a[t-d]) continue;
                    int b=(long long)(t-n+1)*blocks/(end-n);
                    scores[b*q+a[t]%q]+=2-rank[t]+rank[t-d];
                }
                if (*std::max_element(scores.begin(),scores.end())>0) {
                    max_q=std::max(max_q,q); pass=true; break;
                }
            }
            if (!pass) failed.push_back(d);
        }
        std::cout<<"blocks "<<blocks<<" maximum successful q "<<max_q<<" unresolved";
        for (int d : failed) std::cout<<' '<<d;
        std::cout<<'\n';
    }
}
