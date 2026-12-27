// The rare sites above height 515. Two phases, a single sweep of 2^29 rows.
#define ZUSHI_LADDER_WORDS 9
#define ZUSHI_UPPER 517
#include "high.hpp"
#include "ring.hpp"

namespace {
constexpr int height=516, bit=104, length=4*T;
Ring<base,height> run;
int count488[2][2]{};
int remaining[2]{};

Shifted initial_choices(int r){
    Future a=open_edges[r%short_period];
    a.x[top/64]|=~Word(0)<<(top%64);
    for(int k=top/64+1;k<K;++k)a.x[k]=~Word(0);
    assert(!a.has(0));
    return Shifted::shift(r,a);
}

int finish(int r,Future& x,const Shifted& a){
    int selected=-1;
    if(!x.has(0)){
        const Future& allowed=extra[r%block][height-top];
        for(int k=0;k<K;++k){
            Word w=a.get(r,k)&allowed.x[k]&~x.x[k];
            if(w){
                x.x[k]|=w&-w;
                selected=64*k+std::countr_zero(w);
                break;
            }
        }
    }
    x.advance();
    return selected;
}

void verify(const Future& x){
    auto pending=run.to_config();
    Config low{};
    Beyond high{};
    for(int b=base;b<top;++b)low[b-base]=pending[b-base];
    for(int b=top;b<height;++b)high[b-top]=pending[b-base];
    high[height-top]=x;
    assert(common(active,low)==top && common_later(high)==upper);
}
} // namespace

int main(){
    begin_later([](int,const Line&){});
    run.setup();
    Future x=later[height-top];
    // Compare the first 65536 rows in both representations.
    std::array<int,top> unused{};
    for(int r=short_period;r<3*T;++r){
        auto a=initial_choices(r);
        run.step(r,a,[](int,int){});
        int selected=finish(r,x,a);
        if(r<short_period+65536){
            auto u=scan<false>(r,unused,0,[](int,int){});
            auto left=taller(r,u,[](int,int){});
            for(int k=0;k<K;++k){
                Word other=a.get(r,k);
                if(selected>=0 && selected/64==k)other^=Word(1)<<(selected%64);
                assert(left.x[k]==other);
            }
            if(r+1==short_period+65536)verify(x);
        }
    }
    auto lower=run.to_config();
    Future y=x;
    y.x[bit/64]^=Word(1)<<(bit%64);
    const Future x0=x,y0=y;
    for(int r=0;r<length;++r){
        auto a=initial_choices(r);
        run.step(r,a,[&](int d,int b){
            if(b==488 && (d==101 || d==104))++count488[d==104][r/(2*T)];
        });
        int dx=finish(r,x,a),dy=finish(r,y,a);
        for(int d:{101,104}){
            auto z=path[r%block][d];
            assert(z==64*K || z==104);
            if(z==64*K && (a.get(r,1)>>(d-64)&1)){
                assert(dx==d && dy==d);
                ++remaining[d==104];
                if(d==101)std::printf("gap 101 height 516 h %d\n",H+3*T+r);
            }
        }
    }
    assert(run.to_config()==lower && x==y0 && y==x0);
    for(int d:{101,104}){
        auto& freq=count488[d==104];
        int n=remaining[d==104];
        assert(n>0 && freq[0]!=freq[1]);
        std::printf("gap %d height 516 count %d, height 488 halves %d %d\n",
                    d,n,freq[0],freq[1]);
    }
    std::puts("prefix through 515 returns, height 516 toggles");
}
