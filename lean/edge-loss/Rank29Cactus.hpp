#pragma once
// CactusFromFour.md. Use the fixed price test in place of the search for
// a forward-closed family in the selected rank-four proof programs.
#include "Rank29Prices.hpp"
#include <memory>

namespace {
namespace rank29 {
// A sufficient quick test. Keep weak lower bounds only in the original
// 40 fields. Each mask covers a subset of the price requirements.
struct Mask {
    using Bits=array<uint64_t,2>;
    static constexpr int range=16;
    Bits flags[N][2*range+1]={},target={};

    void add(const Profile &p,int i) {
        int q=i/64;
        uint64_t bit=uint64_t(1)<<(i%64);
        target[q]|=bit;
        for (int j=0;j<N;++j) for (int z=-range;z<=range;++z)
            if (p.v[j]+z+(j>=S)>=0) flags[j][z+range][q]|=bit;
    }
    bool accepts(const Profile &p) const {
        Bits hit{};
        for (int j:{2,5,34,35,4,14,3,12,8,10,38,37,11,29,28,16,18,13,17,
                    36,39,15,9,19,20,21,22,23,24,25,26,27,30,31,32,33,6,7,0,1}) {
            int z=clamp(p.v[j],-range,range);
            const auto &a=flags[j][z+range];
            hit[0]|=a[0];
            hit[1]|=a[1];
            if (hit==target) return true;
        }
        return false;
    }
};

struct Cactus {
    Certificate proof;
    vector<Mask> fast[2];

    static Profile weaken(const Price &c) {
        Profile p;
        p.t=c.t;
        for (int j=0;j<S;++j) if (c.d[j]>=-4) p.v[j]=min(7,c.d[j]);
        for (int j=S;j<N;++j) {
            auto [a,b]=slots[j-S];
            int v=c.total(a,b);
            if (v>=-8) p.v[j]=min(14,v);
        }
        return p;
    }
    explicit Cactus(const Rows &outer):proof(outer) {
        proof.report();
        assert(outer.size()==487 && proof.prices.size()==5635);
        Rows thin[2];
        for (const auto &c:proof.prices) add_ac(thin[c.t],weaken(c));
        for (const auto &c:proof.prices) assert(covers(thin[c.t],weaken(c)));
        for (int t:{0,1}) {
            int i=0;
            for (const auto &z:thin[t]) {
                if (i%128==0) fast[t].emplace_back();
                fast[t].back().add(z,i%128);
                ++i;
            }
        }
    }
    bool test(const Profile &p) const {
#ifndef RANK29_DIRECT
        for (const auto &m:fast[p.t]) if (!m.accepts(p)) return proof.accepts(p);
        return true;
#else
        return proof.accepts(p);
#endif
    }
};

unique_ptr<Cactus> outer;
void prepare(const Rows &cactus,const Rows &basis) {
    outer=make_unique<Cactus>(cactus);
    for (const auto &p:basis) assert(outer->proof.accepts(p));
}
bool allows(const Profile &p) {
    assert(outer);
    return outer->test(p);
}
} // namespace rank29
} // namespace
