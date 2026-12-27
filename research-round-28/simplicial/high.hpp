#pragma once
// Extend the two sweeps of round 27 from height 415 up to upper-1.
#include "../../research-round-27/simplicial/layer_kernel.hpp"

namespace {
constexpr int upper=ZUSHI_UPPER;
static_assert(top==416 && top<upper && upper<=K*64);

using Beyond=std::array<Future,upper-top>;
std::array<Beyond,block> extra;
Beyond later;

Beyond next_later(){
    Beyond a{};
    for(int b=top;b<upper;++b)
        for(int d=0;d<b;++d)
            if((row[d+1].part[b/64]>>(b%64))&1)a[b-top].put(d);
    return a;
}

// Edges of length at least 416 cannot have a smaller height.
template<class Report>
Future taller(int r,Future free,Report report){
    free.x[top/64]|=~Word(0)<<(top%64);
    for(int k=top/64+1;k<K;++k)free.x[k]=~Word(0);
    const auto& allowed=extra[r%block];
    for(int b=top;b<upper;++b){
        auto& busy=later[b-top];
        if(!busy.has(0)){
            for(int k=0;k<K;++k){
                Word yes=free.x[k]&allowed[b-top].x[k]&~busy.x[k];
                if(!yes)continue;
                Word one=yes&-yes;
                busy.x[k]|=one;
                free.x[k]^=one;
                report(k*64+std::countr_zero(one),b);
                break;
            }
        }
        busy.advance();
    }
    return free;
}

int common_later(const Beyond& prev){
    for(int i=0;i<upper-top;++i)if(prev[i]!=later[i])return top+i;
    return upper;
}

template<class Report>
void begin_later(Report report){
    initialize();
    later=next_later();
    for(int r=0;r<block;++r)
        for(int b=top;b<upper;++b)
            for(int d=0;d<=b;++d)
                if(!((bans[r][d].part[b/64]>>(b%64))&1))
                    extra[r][b-top].put(d);
    std::array<int,top> expected{};
    for(int r=0;r<short_period;++r){
        Line old=row;
        expected.fill(-1);
        int count=difference_step(r,expected);
        report(r,old);
        auto free=scan<true>(r,expected,count,[](int,int){});
        int more[upper];
        std::fill_n(more,upper,-1);
        int required=0;
        for(int d=0;d<upper;++d){
            for(int k=top/64;k<K;++k){
                Word added=row[d].part[k]^old[d+1].part[k];
                if(!added)continue;
                int b=64*k+std::countr_zero(added);
                if(top<=b && b<upper){more[d]=b;++required;}
                break;
            }
        }
        taller(r,free,[&](int d,int b){assert(more[d]==b);--required;});
        assert(required==0);
    }
    assert(compare()>=base && active==next_endpoints() && later==next_later());
}
} // namespace
