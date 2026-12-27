// One full lower period. Alter any of the 488 pending bits, or all of them.
#define ZUSHI_LADDER_WORDS 8
#define ZUSHI_UPPER 488
#include "high.hpp"

namespace {
constexpr int m=upper, changed=163;
static_assert(m<64*K);
std::array<Future,block> choices;
Future all;

void write_bit(Future& f,int j,bool value){
    Word bit=Word(1)<<(j%64);
    if(value)f.x[j/64]|=bit;
    else f.x[j/64]&=~bit;
}

Future external(int r,Future f){
    for(int k=0;k<K;++k)f.x[k]&=choices[r%block].x[k];
    assert(!f.has(0));
    return f;
}

Future simple(Future a,const Future& good){
    if(!a.has(0)){
        for(int k=0;k<K;++k){
            Word w=good.x[k]&~a.x[k];
            if(w){a.x[k]|=w&-w;break;}
        }
    }
    a.advance();
    return a;
}

// With a single perturbation, a comparison routes it to just one output.
// OR records which outputs occur for at least one perturbation.
void step(Future& x,Future& live,const Future& good){
    bool carry=!x.has(0);
    bool flip=live.has(0);
    for(int k=0;k<K;++k){
        if(!carry && !flip)break;
        for(Word w=good.x[k];w;w&=w-1){
            int j=64*k+std::countr_zero(w);
            bool other=x.has(j),also=live.has(j);
            if(carry==other){
                write_bit(live,j,!carry&&(flip||also));
                flip=carry&&(flip||also);
            }else if(carry){
                write_bit(x,j,true);
                write_bit(live,j,flip);
                carry=false;
                flip=also;
            }
            if(!carry && !flip)break;
        }
    }
    x.advance();
    live.advance();
}

int weight(const Future& x){
    int w=0;
    for(Word y:x.x)w+=std::popcount(y);
    return w;
}

Future changes(Future x,const Future& y){
    for(int k=0;k<K;++k)x.x[k]^=y.x[k];
    return x;
}

// For selected rows, compare the simultaneous computation with direct probes.
void check_and_step(Future& x,Future& live,const Future& good,bool check_all){
    if(!check_all){step(x,live,good);return;}
    Future next=simple(x,good),possible{};
    for(int j=0;j<m;++j)if(live.has(j)){
        Future a=x;
        write_bit(a,j,!x.has(j));
        Future d=changes(simple(a,good),next);
        assert(weight(d)<=1);
        for(int k=0;k<K;++k)possible.x[k]|=d.x[k];
    }
    step(x,live,good);
    assert(x==next && live==possible);
}
} // namespace

int main(){
    begin_later([](int,const Line&){});
    Future x{};
    for(int j=0;j<m;++j){
        if(row[j+1].part[m/64]>>(m%64)&1)x.put(j);
        all.put(j);
    }
    for(int r=0;r<block;++r)for(int j=0;j<=m;++j)
        if(!(bans[r][j].part[m/64]>>(m%64)&1))choices[r].put(j);
    std::array<int,top> unused{};
    auto prepare=[&](int r){
        auto u=scan<false>(r,unused,0,[](int,int){});
        auto v=taller(r,u,[](int,int){});
        return external(r,v);
    };
    for(int r=short_period;r<T;++r)x=simple(x,prepare(r));
    Config low=active;
    Beyond high=later;
    Future y=x;
    write_bit(y,changed,!x.has(changed));
    const Future x0=x,y0=y;
    Future live_x=all,live_y=all;
    int count=0,last=0,maximum=0;
    for(int r=0;r<2*T;++r){
        Future good=prepare(r);
        if(count<m-1){
            bool probe=r<1024 || r==last || r%16384==0;
            check_and_step(x,live_x,good,probe);
            check_and_step(y,live_y,good,probe);
            if(weight(live_x)==1 && weight(live_y)==1){
                assert(live_x==live_y && live_x==changes(x,y));
                ++count;
                maximum=std::max(maximum,r+1-last);
                last=r+1;
                if(count==1 || count==m-1){
                    std::printf("intervals %d rows %d maximum %d\n",count,last,maximum);
                    std::fflush(stdout);
                }
                live_x=live_y=all;
            }
        }else{
            x=simple(x,good);
            y=simple(y,good);
        }
    }
    assert(count==m-1 && common(low,active)==top && common_later(high)==upper);
    assert(x==y0 && y==x0);
    std::printf("all %d bits, two images exchanged, difference %d\n",m,changed);
}
