// Test every length-(r+1) binary replacement of each length-r seed factor.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
int main(int argc, char** argv) {
    if (argc != 4) return 2;
    std::ifstream seedfile(argv[1]);
    std::string seed;
    seedfile >> seed;
    const int n=seed.size(), r=std::stoi(argv[2]), l=r+1;
    if (n!=3749 || seed.find_first_not_of("ab")!=std::string::npos || r<0 || r>12) return 2;
    std::vector<int> pre(n+1), block(l+1);
    for (int j=0;j<n;++j) pre[j+1]=pre[j]+(seed[j]=='b');
    long long tested=0, survivors=0;
    int largest=0, maxpos=-1,maxcode=-1;
    for (int p=0;p+r<=n;++p) for (int code=0;code<(1<<l);++code) {
        ++tested;
        for (int j=0;j<l;++j) block[j+1]=block[j]+((code>>j)&1);
        const int shift=pre[p]+block[l]-pre[p+r];
        const auto count=[&](int t) {
            if (t<=p) return pre[t];
            if (t>=p+l) return pre[t-1]+shift;
            return pre[p]+block[t-p];
        };
        int first=0;
        for (int h=3;3*h<=n+1 && !first;++h)
            for (int i=std::max(0,p-3*h+1);i<=std::min(n+1-3*h,p+l-1);++i) {
                int a=count(i), b=count(i+h), c=count(i+2*h);
                if (a+c==2*b && b+count(i+3*h)==2*c) {first=h;break;}
            }
        if (!first) {
            ++survivors;
            if (survivors==1) {
                std::string ins;
                for (int j=0;j<l;++j) ins+=((code>>j)&1)?'b':'a';
                std::ofstream out(argv[3]);out<<seed.substr(0,p)<<ins<<seed.substr(p+r)<<'\n';
                if (!out) return 2;
            }
        }
        if (first>largest) {largest=first;maxpos=p;maxcode=code;}
    }
    std::cout<<"replace "<<r<<" by "<<l<<" attempts "<<tested<<" survivors "<<survivors
             <<" max_first_period "<<largest<<" extremal_start "<<maxpos<<" extremal_code "<<maxcode<<'\n';
}
