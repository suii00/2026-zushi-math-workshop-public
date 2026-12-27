// Multiple copies of the lower period are checked as simultaneous bit planes.
#pragma once
#define ZUSHI_LADDER_WORDS ((ZUSHI_UPPER+63)/64)
#include "high.hpp"
#include "ring.hpp"
#include "panel.hpp"

namespace {
constexpr int cut=516, first_d=101, length=4*T;
using Faces=Panel<cut,upper,copies>;
Ring<base,cut> low;
Ring<cut,upper> high_ring;
Faces high_faces;
Word require[block][3]{};

struct Result {
    int freq[2]{};
    int peak{};
    int first_changed[copies]{};
    long long missing{};
    void record(int b,Word mask){
        peak=std::max(peak,b);
        for(int j=1;j<copies;j*=2){
            Word shifted=((mask<<j)&Faces::all)|(mask>>(copies-j));
            if(shifted!=mask && (!first_changed[j]||first_changed[j]>b))
                first_changed[j]=b;
        }
    }
};
Result ans[D+1]{};

int height_for(int d){
    return d==102?494:(d==103?490:488);
}
Shifted initial_choices(int r){
    Future a=open_edges[r%short_period];
    a.x[top/64]|=~Word(0)<<(top%64);
    for(int k=top/64+1;k<K;++k)a.x[k]=~Word(0);
    assert(!a.has(0));
    return Shifted::shift(r,a);
}

void verify(){
    auto pending=low.to_config();
    auto later_part=high_ring.to_config();
    Config small{};
    Beyond large{};
    for(int b=base;b<top;++b)small[b-base]=pending[b-base];
    for(int b=top;b<cut;++b)large[b-top]=pending[b-base];
    for(int b=cut;b<upper;++b)large[b-top]=later_part[b-cut];
    assert(common(active,small)==top && common_later(large)==upper);
}

void prepare(){
    begin_later([](int,const Line&){});
    for(int r=0;r<block;++r)for(int d=first_d;d<=D;++d){
        auto z=path[r][d];
        if(z==64*K)require[r][d/64]|=Word(1)<<(d%64);
        else assert(z<=192);
    }
    low.setup();
    high_ring.setup();
    std::array<int,top> unused{};
    for(int r=short_period;r<3*T;++r){
        auto a=initial_choices(r);
        low.step(r,a,[](int,int){});
        high_ring.step(r,a,[](int,int){});
        if(r<short_period+65536){
            auto u=scan<false>(r,unused,0,[](int,int){});
            auto left=taller(r,u,[](int,int){});
            for(int k=0;k<K;++k)assert(left.x[k]==a.get(r,k));
            if(r+1==short_period+65536)verify();
        }
    }
}

int used516[copies]{};
int first109=-1;
Word marked109=0;

// Deliberately follow one possible phase at a time for the first rows.
void compare_row(int r,const Shifted& initial,const Future& left,
                 Faces::Bundle& check,const Word (&selection)[upper-cut][upper]){
    Future expect{};
    for(int j=0;j<copies;++j){
        Future f{};
        for(int k=0;k<K;++k)f.x[k]=initial.get(r,k);
        for(int b=cut;b<upper;++b){
            auto& x=check[j][b-cut];
            int chosen=-1;
            if(!x.has(0)){
                for(int k=0;k<K;++k){
                    Word w=f.x[k]&extra[r%block][b-top].x[k]&~x.x[k];
                    if(!w)continue;
                    x.x[k]|=w&-w;
                    f.x[k]^=w&-w;
                    chosen=64*k+std::countr_zero(w);
                    break;
                }
            }
            x.advance();
            if(chosen>=0)assert((selection[b-cut][chosen]>>j)&1);
        }
        for(int k=0;k<K;++k)expect.x[k]|=f.x[k];
    }
    assert(expect==left);
    if(r+1==65536){
        Faces::Bundle rotated{};
        for(int j=0;j<copies;++j)rotated[(j+1)%copies]=check[j];
        high_faces.check(rotated);
    }
}

void solve(){
    auto lower=low.to_config();
    Faces::Bundle states{};
    states.fill(high_ring.to_config());
    for(auto [j,b,d]:toggles){
        assert(0<j && j<copies && cut<=b && b<upper && 0<=d && d<b);
        states[j][b-cut].x[d/64]^=Word(1)<<(d%64);
    }
    high_faces.setup(states);
    auto check=states;
    static Word selection[upper-cut][upper]{};
    for(int r=0;r<length;++r){
        auto a=initial_choices(r);
        low.step(r,a,[&](int d,int b){
            if(unsigned(d-first_d)<=unsigned(D-first_d) && b==height_for(d))
                ++ans[d].freq[r/(length/2)];
        });
        if(r<65536)for(auto& one:selection)std::fill_n(one,upper,Word(0));
        auto left=high_faces.select(r,a,[&](int d,int b,Word mask){
            if(r<65536)selection[b-cut][d]|=mask;
            if(unsigned(d-first_d)<=unsigned(D-first_d))ans[d].record(b,mask);
            if(d==109 && b==516){
                for(int j=0;j<copies;++j)used516[j]+=(mask>>j)&1;
                if(first109<0 && (mask&1)!=((mask>>1)&1)){
                    first109=r;
                    marked109=mask;
                }
            }
        });
        if(r<65536)compare_row(r,a,left,check,selection);
        for(int k=1;k<=2;++k){
            Word w=left.x[k]&require[r%block][k];
            for(;w;w&=w-1){
                int d=64*k+std::countr_zero(w);
                ans[d].missing+=std::popcount(high_faces.unfilled(r,d));
            }
        }
    }
    assert(lower==low.to_config());
    high_faces.check(states);
}

void output(){
    for(int d=first_d;d<=D;++d){
        const Result& z=ans[d];
        assert(z.freq[0]!=z.freq[1]);
        std::printf("gap %d peak %d missing %lld base %d/%d",d,z.peak,z.missing,z.freq[0],z.freq[1]);
        for(int j=1;j<copies;j*=2)std::printf(" step%d %d",j,z.first_changed[j]);
        std::puts("");
    }
    assert(first109>=0 && used516[0]==used516[1]);
    std::printf("gap 109 height 516 totals %d/%d, h %d mask %llu\n",used516[0],
                used516[1],H+3*T+first109,(unsigned long long)marked109);
    std::puts("lower period verified and phases connected");
}
} // namespace
