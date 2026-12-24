// Thresholds in the complete rectangular domain 0<=a<=5, 0<=b<=1024.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <utility>
#include <vector>

struct State {
    int threshold = 0;
    int witness = -1;
    std::vector<std::pair<int,int>> active;
};

int main() {
    constexpr int amax=5, bmax=1024, last=16*bmax, infinity=2*last+1;
    std::vector<std::vector<State>> rows(amax+1,std::vector<State>(bmax+1));
    for (int c=0;c<=last;++c) {
        for(int a=0;a<=amax;++a) for(int b=0;b<=bmax;++b) {
            auto &row=rows[a][b];
            auto &candidates=row.active;
            while(!candidates.empty() && candidates.back().second<c) candidates.pop_back();
            int t=candidates.empty()?infinity:c-candidates.back().first;
            for(int move=1;move<t && move<=std::max(a,b);++move) {
                if((move<=a && rows[a-move][b].threshold>2*move) ||
                   (move<=b && rows[a][b-move].threshold>2*move)) t=move;
            }
            row.threshold=t;
            if(t==infinity) {
                assert(row.witness<0);
                row.witness=c;
            }
            if(t>=3) {
                const int expires=c+(t-1)/2;
                while(!candidates.empty() && candidates.back().second<=expires) candidates.pop_back();
                candidates.emplace_back(c,expires);
            }
        }
    }
    for(int b=0;b<=bmax;++b) std::cout << b << ' ' << rows[5][b].witness << '\n';
}
