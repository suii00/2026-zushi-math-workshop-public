// Certify a bound on the number of recurrent states using two short blocks.
// The phase and masks come from trace.cpp.
#define ZUSHI_UPPER 592
namespace {
constexpr int cycle=16,copies=2*cycle;
[[maybe_unused]] void solve();
[[maybe_unused]] void output();
}
#include "seeds.hpp"
#include "phase_kernel.hpp"

namespace {
constexpr int first_height=260, late=574;
constexpr int cap_rows=1<<18;
void write_bit(Future& f,int j,bool value){
    Word bit=Word(1)<<(j%64);
    if(value)f.x[j/64]|=bit;
    else f.x[j/64]&=~bit;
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
    for(int j=0;j<upper;++j)if(live.has(j)){
        Future a=x;
        write_bit(a,j,!x.has(j));
        Future d=changes(simple(a,good),next);
        assert(weight(d)<=1);
        for(int k=0;k<K;++k)possible.x[k]|=d.x[k];
    }
    step(x,live,good);
    assert(x==next && live==possible);
}


struct Test{
    Future x, y, live;
    int phase=0, first_at=0, final_at=0;
    void reset(int b){
        live={};
        for(int i=0;i<b;++i)live.put(i);
    }
    void run(int b,const Future& good,int r){
        bool probe=r<2 || r%32768==0 || r==first_at;
        if(phase==0){
            check_and_step(x,live,good,probe);
            if(weight(live)<=1){
                first_at=r+1;
                if(!weight(live)){phase=2;final_at=r+1;return;}
                y=changes(x,live);
                reset(b);
                phase=1;
            }
        }else if(phase==1){
            check_and_step(y,live,good,probe);
            x=simple(x,good);
            if(x==y){phase=2;final_at=r+1;return;}
            if(weight(live)<=1){
                assert(live==changes(x,y));
                final_at=r+1;
                phase=3;
            }
        }else x=simple(x,good);
    }
};

Test tests[upper];
Future allowed[block][upper];

void start(){
    load_seeds(cut,late,cycle);
    load_seeds(late,upper,copies);
    std::string unused;
    assert(!(std::cin>>unused) && std::cin.eof());
    prepare();
    auto middle=low.to_config();
    auto high=high_ring.to_config();
    for(auto [j,b,d]:toggles)if(j==cycle)
        high[b-cut].x[d/64]^=Word(1)<<(d%64);
    for(int b=2;b<upper;++b){
        auto& a=tests[b];
        if(b<base){
            for(int j=0;j<b;++j)
                if(saved[j+1].part[b/64]>>(b%64)&1)a.x.put(j);
        }else a.x=b<cut?middle[b-base]:high[b-cut];
        if(b<first_height)a.phase=2;
        else a.reset(b);
        for(int r=0;r<block;++r)
            for(int d=1;d<=b;++d)
                if(!(bans[r][d].part[b/64]>>(b%64)&1))allowed[r][b].put(d);
    }
}

void certify(){
    for(int r=0;r<cap_rows;++r){
        Future remaining;
        remaining.x.fill(~Word(0));
        remaining.x[0]^=1; // difference 0 was taken at height 1
        bool done=true;
        auto ref=initial_choices(r);
        low.step(r,ref,[](int,int){});
        for(int b=2;b<upper;++b){
            if(b==base)for(int d=0;d<top;++d)
                assert(remaining.has(d)==open_edges[r%short_period].has(d));
            if(b==cut)for(int k=0;k<K;++k)assert(remaining.x[k]==ref.get(r,k));
            auto& a=tests[b];
            Future good;
            for(int k=0;k<K;++k)good.x[k]=remaining.x[k]&allowed[r%block][b].x[k];
            if(!a.x.has(0)){
                for(int k=0;k<K;++k){
                    Word choices=good.x[k]&~a.x.x[k];
                    if(choices){remaining.x[k]^=choices&-choices;break;}
                }
            }
            a.run(b,good,r);
            done &= a.phase>=2;
        }
        if(done)break;
    }
    int count=0, last=0;
    for(int b=first_height;b<upper;++b){
        auto& a=tests[b];
        assert(a.phase>=2 && a.final_at>0);
        std::printf("height %d bound %d first %d end %d\n",
                    b,a.phase-1,a.first_at,a.final_at);
        count+=a.phase==2;
        last=std::max(last,a.final_at);
    }
    std::printf("heights %d..%d singles %d longest %d\n",
                first_height,upper-1,count,last);
}
} // namespace

int main(){
    start();
    certify();
}
