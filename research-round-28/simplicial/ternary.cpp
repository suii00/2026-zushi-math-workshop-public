// Three-valued evaluation of one-period CN(6,2) circuits.
// The input masks and their binary reconstruction follow recurrent.cpp.
#ifdef NDEBUG
#error "Enable assertions to certify the masks."
#endif
#define ZUSHI_LADDER_WORDS 6
#include "../../research-round-27/simplicial/layer_kernel.hpp"

namespace {
constexpr int count_rows=1<<16, ceiling=260;
using Point=std::array<Word,5>;
static_assert(ceiling<=64*int(Point{}.size()) && ceiling<base);
std::array<Point,count_rows> open, inputs;
short selected[count_rows][ceiling];

int advance(Point& x,const Point& good){
    int d=-1;
    if(!(x[0]&1)){
        for(int k=0;k<int(x.size());++k){
            Word w=good[k]&~x[k];
            if(!w)continue;
            d=64*k+std::countr_zero(w);
            x[k]|=w&-w;
            break;
        }
    }
    for(int k=0;k+1<int(x.size());++k)x[k]=(x[k]>>1)|(x[k+1]<<63);
    x.back()>>=1;
    return d;
}

void prepare(){
    initialize();
    for(int r=0;r<count_rows;++r){
        Line old=row;
        std::array<int,top> expected{};
        expected.fill(-1);
        int count=difference_step(r,expected);
        scan<true>(r,expected,count,[](int,int){});
        std::fill_n(selected[r],ceiling,short(-1));
        for(int d=0;d<ceiling;++d){
            for(int k=d/64;64*k<ceiling;++k){
                Word w=old[d+1].part[k]^row[d].part[k];
                if(!w)continue;
                int b=64*k+std::countr_zero(w);
                if(b<ceiling){
                    assert(b>=d && selected[r][b]==-1);
                    selected[r][b]=short(d);
                }
                break;
            }
        }
        assert(selected[r][0]==-1 && selected[r][1]==0);
        open[r].fill(~Word(0));
        open[r][0]^=1;
    }
    assert(compare()==ceiling && common(active,next_endpoints())==top);
}

Point actual(int b){
    Point x{};
    for(int j=0;j<b;++j)
        if(saved[j+1].part[b/64]>>(b%64)&1)x[j/64]|=Word(1)<<(j%64);
    return x;
}

int record(int b,Point x){
    // A difference can be removed from the remaining inputs only when
    // the original boundaries, not the hypothetical ones, are being used.
    std::array<Point,block> available{};
    for(int r=0;r<block;++r)
        for(int d=1;d<=b;++d)
            if(!(bans[r][d].part[b/64]>>(b%64)&1))
                available[r][d/64]|=Word(1)<<(d%64);
    for(int r=0;r<count_rows;++r){
        for(int k=0;k<int(x.size());++k)
            inputs[r][k]=open[r][k]&available[r%block][k];
        int d=advance(x,inputs[r]);
        assert(d==selected[r][b]);
        if(d>=0)open[r][d/64]^=Word(1)<<(d%64);
    }
    assert(x==actual(b));
    int p=count_rows;
    while(p>1 && std::equal(inputs.begin(),inputs.begin()+p/2,inputs.begin()+p/2))
        p/=2;
    return p;
}

void ambiguity(int b){
    Point lo{},hi{};
    for(int k=0;k<b;++k)hi[k/64]|=Word(1)<<(k%64);
    auto p=record(b,actual(b));
    int steps=0;
    for(;;){
        auto a=lo,z=hi;
        for(int r=0;r<p;++r){
            // The inversion exchanges the two endpoint sources.
            // advance() inverts each first bit, then sorts and shifts.
            auto flip=(lo[0]^hi[0])&1;
            lo[0]^=flip;
            hi[0]^=flip;
            advance(lo,inputs[r]);
            advance(hi,inputs[r]);
        }
        if(lo==a && hi==z)break;
        for(int k=0;k<int(lo.size());++k){
            assert(!(a[k]&~lo[k]) && !(hi[k]&~z[k]) && !(lo[k]&~hi[k]));
        }
        ++steps;
        assert(steps<=b);
    }
    int m=0;
    for(int k=0;k<int(lo.size());++k)m+=std::popcount(lo[k]^hi[k]);
    int swaps=-1;
    if(m>0){
        auto trial=lo;
        for(int r=0;r<p;++r)advance(trial,inputs[r]);
        swaps=0;
        for(int j=0;j<int(lo.size());++j)swaps^=(std::popcount(trial[j]^lo[j])&1);
    }
    std::printf("b %d p %d m %d steps %d flip %d\n",b,p,m,steps,swaps);
}
}
int main(){
    prepare();
    for(int b=2;b<ceiling;++b)ambiguity(b);
}
