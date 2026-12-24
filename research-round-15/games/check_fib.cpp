// Independent dense recurrence in (a,b,c) lexicographic order, scanning legal takes literally.
#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>

int main(int argc, char **argv) {
    assert(argc == 2);
    std::ifstream input(argv[1]);
    std::vector<int> witness(1025);
    int height=0, swaps=0;
    for(int b=0;b<=1024;++b) {
        int read=-1;
        input>>read>>witness[b];
        assert(read==b && witness[b]>=0);
        height=std::max(height,witness[b]);
        swaps+=witness[b]>1024;
        if(b>=5) assert(witness[b]<=6*b);
    }
    const int pitch=height+1, never=2*height+1;
    std::vector<unsigned short> dp(6*1025*pitch);
    for(int a=0;a<=5;++a) for(int b=0;b<=1024;++b) {
        auto *row=dp.data()+(a*1025+b)*pitch;
        for(int c=0;c<=height;++c) {
            int t=1, limit=std::max({a,b,c});
            for(;t<=limit;++t) {
                if((t<=c && row[c-t]>2*t) ||
                   (t<=b && row[c-t*pitch]>2*t) ||
                   (t<=a && row[c-t*1025*pitch]>2*t)) break;
            }
            row[c]=t<=limit?t:never;
            if(a==5) assert((row[c]==never)==(c==witness[b]));
        }
    }
    std::cout<<"dense thresholds, all 1025 rows agree; largest c "<<height
             <<" at b "<<std::find(witness.begin(),witness.end(),height)-witness.begin()
             <<"; additional partners beyond 1024: "<<swaps<<"\n";
}
