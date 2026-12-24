// Slice the recurrence by third-pile size. Only still-winning remainders are kept.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <utility>
#include <vector>
int id(int x,int y) { if (x>y) std::swap(x,y); return y*(y+1)/2+x; }
struct Row { int t=0, complement=-1, peak=0, first=0; std::vector<std::pair<int,int>> options; };
int main(int argc,char** argv) {
    if (argc!=3) return 2;
    int bmax=std::stoi(argv[1]), cap=std::stoi(argv[2]);
    if (bmax<0 || cap<bmax || cap>1000000) return 2;
    int inf=2*cap+1;
    std::vector<Row> rows(id(bmax,bmax)+1);
    for(int n=0;n<=cap;++n) for(int b=0;b<=bmax;++b) for(int a=0;a<=b;++a) {
        auto &r=rows[id(a,b)]; auto &s=r.options;
        while (!s.empty() && s.back().second<n) s.pop_back();
        int t=s.empty()?inf:n-s.back().first;
        for (int k=1;k<t && k<=b;++k) {
            if ((k<=a && rows[id(a-k,b)].t>2*k) || rows[id(a,b-k)].t>2*k) t=k;
        }
        r.t=t;
        if(t==inf) { assert(r.complement==-1); r.complement=n; }
        else if(t>r.peak) { r.peak=t; r.first=n; }
        if(t>2) {
            int until=n+(t-1)/2;
            // A later remainder is a smaller take with a later expiry.
            while(!s.empty() && s.back().second<=until) s.pop_back();
            s.emplace_back(n,until);
        }
    }
    std::cout<<"a,b,complement,max_winning_take,first_max\n";
    for(int b=0;b<=bmax;++b) for(int a=0;a<=b;++a) {
        auto &r=rows[id(a,b)];
        std::cout<<a<<','<<b<<','<<r.complement<<','<<r.peak<<','<<r.first<<'\n';
    }
}
