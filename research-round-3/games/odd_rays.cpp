// CN(6,2). For each edge, cache whether the closed lower rectangle meets a losing position.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Position = std::array<int, 6>;
class Box {
    Position stride, radix;
    std::vector<uint8_t> flags;
    size_t index(Position x) const {
        size_t loc = 0;
        for (int j = 0; j < 6; ++j) loc += x[j] * stride[j];
        return loc;
    }
public:
    Box(Position limits) {
        size_t cells = 1;
        for (int j = 5; j >= 0; --j) {
            radix[j] = limits[j] + 1;
            stride[j] = cells;
            cells *= radix[j];
        }
        flags.resize(cells);
        Position x{};
        for (size_t at = 0; at < cells; ++at) {
            int covered = 0;
            for (int j = 0; j < 6; ++j) {
                if (!x[j]) continue;
                int incident = (1 << j) | (1 << ((j+5)%6));
                covered |= flags[at-stride[j]] & incident;
            }
            flags[at] = covered ? covered : 127;
            if (x[3] <= 7 && x[5] <= 7) {
                bool direct = true;
                for (int j=0; j<6; ++j) {
                    int k=(j+1)%6;
                    for (int a=0; a<=x[j]; ++a)
                        for (int b=0; b<=x[k]; ++b)
                            if (a+b && (flags[at-a*stride[j]-b*stride[k]] & 64)) direct=false;
                }
                assert(direct == losing(x));
            }
            for (int j=5; j>=0; --j) {
                if (++x[j] < radix[j]) break;
                x[j]=0;
            }
        }
    }
    int flags_at(Position x) const { return flags[index(x)]; }
    bool losing(Position x) const { return flags[index(x)] & 64; }
};
// Both the tested position and all one-stone predecessors have a representative.
Position canonical(Position x) {
    int h=std::min(x[3],x[5]);
    int g=h<7 ? h : 7+(h-7)%8;
    x[3]=g+std::min(6,x[3]-h);
    x[5]=g+std::min(6,x[5]-h);
    return x;
}

int main() {
    Box table({1,4,1,20,3,20});
    int tested=0;
    for (int a=0; a<=1; ++a) for (int b=0; b<=4; ++b)
    for (int c=0; c<=1; ++c) for (int e=0; e<=3; ++e)
    for (int u=0; u<=22; ++u) for (int v=0; v<=22; ++v) {
        if (std::min(u,v)>15 || std::abs(u-v)>7) continue;
        Position x{a,b,c,u,e,v};
        int covered=0;
        for (int j=0; j<6; ++j) {
            if (!x[j]) continue;
            Position y=x;
            --y[j];
            int mask=table.flags_at(canonical(y));
            covered |= mask & ((1<<j) | (1<<((j+5)%6)));
        }
        assert(table.flags_at(canonical(x))==(covered ? covered : 127));
        ++tested;
    }
    std::cout << "verified local recurrences: " << tested << "\n";
    for (Position base : std::vector<Position>{{1,3,1,6,1,7},{1,3,1,6,2,6},
             {1,4,1,5,1,7},{1,4,1,5,2,6},{1,4,1,5,3,5}}) {
        std::cout<<"base ";
        for (int size:base) std::cout<<size<<" ";
        std::cout<<"; P in t=0..9:";
        for (int t=0; t<10; ++t) {
            Position x=base;
            x[3]+=t; x[5]+=t;
            if (table.losing(canonical(x))) std::cout<<" "<<t;
        }
        std::cout<<"\n";
    }
}
