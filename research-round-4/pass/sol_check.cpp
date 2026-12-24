// Legal-move DP on the full rectangular grid, independent of mex or sorting.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>

using U64 = uint64_t;
using Mask = unsigned __int128;
using Triple = std::array<int,3>;

struct Game {
    const int A,B,C;
    std::vector<unsigned char> status; // one bit for each pass flag
    Game(int A, int B, int C): A(A),B(B),C(C),status(A*B*C) {
        for (int p=0; p<2; ++p) {
            std::vector<bool> rayBC(B*C), rayAC(A*C), rayAB(A*B);
            for(int a=0;a<A;++a) for(int b=0;b<B;++b) for(int c=0;c<C;++c) {
                int ab=a*B+b, ac=a*C+c, bc=b*C+c;
                auto& s=status[ab*C+c];
                if(rayBC[bc] || rayAC[ac] || rayAB[ab] || (p && (a||b||c) && (s&1)))
                    continue;
                s |= 1<<p;
                rayBC[bc]=rayAC[ac]=rayAB[ab]=true;
            }
        }
    }
    bool losing(int a,int b,int c) const {
        return status[(a*B+b)*C+c]&2;
    }
    U64 mask(Triple q, int r) const {
        U64 m=0;
        for(int i=0;i<r;++i) for(int j=0;j<r;++j) for(int k=0;k<r;++k)
            if (losing(r*q[0]+i,r*q[1]+j,r*q[2]+k))
                m |= U64{1}<<((i*r+j)*r+k);
        return m;
    }
};

U64 swap12(U64 m) {
    U64 out=0;
    for(int i=0;i<4;++i) for(int j=0;j<4;++j) for(int k=0;k<4;++k)
        if((m>>(16*i+4*j+k))&1) out |= U64{1}<<(16*j+4*i+k);
    return out;
}

void baseline() {
    const Game game(512,512,1024);
    std::set<U64> old, fixed_order;
    size_t nonzero=0;
    for(int a=0;a<128;++a) for(int b=0;b<128;++b) for(int c=0;c<256;++c) {
        auto m=game.mask({a,b,c},4);
        fixed_order.insert(m);
        if(a<=b && m) { old.insert(m); ++nonzero; }
    }
    auto orbit=old;
    for(auto m:old) orbit.insert(swap12(m));
    auto overlap=std::count_if(old.begin(),old.end(),[&](U64 m){return old.count(swap12(m));});
    assert(nonzero==34038 && old.size()==14172 && fixed_order.size()==26218);
    assert(orbit.size()+1==fixed_order.size() && game.mask({0,0,255},4)==0);
    std::cout << "Appendix A: " << nonzero << " nonempty prefixes, " << old.size()
              << " masks; swap overlap " << overlap << ", swap union "
              << orbit.size() << ", with zero " << fixed_order.size() << '\n';
}

void witnesses(const std::string& path) {
    Game game(332,332,332);
    std::map<Mask,uint32_t> reps;
    std::set<U64> only2;
    for(int h=82;h<=83;++h) {
        for(int a=0;a<h;++a) for(int b=0;b<h;++b) for(int c=0;c<h;++c) {
            if(h==83 && std::max({a,b,c})<82) continue;
            Triple q{a,b,c};
            auto two=game.mask(q,4);
            only2.insert(two);
            Mask sig=0;
            for(int r:{1,2,4}) {
                auto m=game.mask(q,r);
                for(int j=0;j<r*r*r;++j) sig=(sig<<1) | ((m>>j)&1);
            }
            uint32_t code=(a*128+b)*128+c;
            auto [it,fresh]=reps.try_emplace(sig,code);
            if(!fresh) it->second=std::min(it->second,code);
        }
        std::cout << "H=" << h << ": " << reps.size() << " profiles; 2 columns only "
                  << only2.size() << '\n';
        assert(reps.size()==(h==82?13953:14286));
    }
    assert(reps.begin()->first==0 && reps.begin()->second==2);
    std::ofstream out(path,std::ios::binary);
    for(auto [sig,code]:reps) {
        for(int j=0;j<3;++j) out.put(char(code>>(8*j)));
        for(int j=0;j<10;++j) out.put(char(sig>>(8*j)));
    }
    out.close();
    assert(out);
}

int main(int argc,char** argv) {
    if(argc!=2) return 2;
    baseline();
    witnesses(argv[1]);
}
