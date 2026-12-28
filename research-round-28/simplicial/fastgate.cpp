// Follow candidate phases and compare every pair of positions one cycle apart.
#ifdef NDEBUG
#error Assertions are required
#endif
#define ZUSHI_UPPER 658
namespace {
constexpr int cycle=32, copies=2*cycle;
[[maybe_unused]] void solve();
[[maybe_unused]] void output();
}
#include "seeds.hpp"
#include "phase_kernel.hpp"

namespace {
constexpr int lower_repeats=16, second=574, third=592;
constexpr int start_gap=111;
int stop=upper;
constexpr Word half=(Word(1)<<cycle)-1;
constexpr long long start=H+3*T;
static_assert(cycle==32 && copies==64);
struct Stats {
    int peak[2]{};
    long long left[2]{}, last_difference=-1;
    int half_first=upper;
    long long peaks[upper]{};

    void see(int r,int b,Word raw){
        Word early=raw&half, late=raw>>cycle;
        if(early)peak[0]=std::max(peak[0],b);
        if(late){
            peak[1]=std::max(peak[1],b);
            peaks[b]+=std::popcount(late);
            if((late^(late>>(cycle/2)))&((Word(1)<<(cycle/2))-1))
                half_first=std::min(half_first,b);
        }
        if(early!=late){
            int j=std::bit_width(early^late)-1;
            last_difference=std::max(last_difference,start+1LL*j*length+r);
        }
    }
    void skip(Word raw){
        left[0]+=std::popcount(raw&half);
        left[1]+=std::popcount(raw>>cycle);
    }
};

Stats results[D+1]{};
static Word selected[upper-cut][upper]{};
static Faces::Bundle states{}, naive{};

void install(){
    states.fill(high_ring.to_config());
    for(auto [j,b,i]:toggles){
        assert(0<j && j<copies && cut<=b && b<upper && 0<=i && i<b);
        auto flip=[&](int z){states[z][b-cut].x[i/64]^=Word(1)<<(i%64);};
        if(second<=b && b<third && j>=lower_repeats){
            if(j<2*lower_repeats)
                for(int z=j;z<copies;z+=lower_repeats)flip(z);
        }else flip(j);
    }
    // The proof uses heights b<stop. All higher slots are inert.
    for(int b=stop;b<upper;++b){
        for(auto& row:states)row[b-cut]={};
        for(auto& row:extra)row[b-top]={};
    }
    high_faces.setup(states);
    naive=states;
}

// One bit per phase. At each height, issue edges in order of increasing d.
// This is the selection rule in panel.hpp, clearing all masks on each row.
template<class Report>
Future choose(int r,const Shifted& retained,Report report){
    auto& data=high_faces;
    Future left{};
    for(int k=0;k<K;++k)left.x[k]=retained.get(r,k);
    assert(!left.has(0));
    std::fill_n(data.seen,stop,Word(0));
    int first=0;
    while(first<K && !left.x[first])++first;
    auto& now=data.busy[r&1023];
    const auto& permission=data.permitted[r%block];
    for(int b=cut;b<stop;++b){
        int i=b-cut;
        Word pending=Faces::all^now[i];
        now[i]=0;
        if(!pending)continue;
        for(int k=first;k<K;++k){
            Word w=left.x[k]&permission[i].x[k];
            for(;w;w&=w-1){
                int d=64*k+std::countr_zero(w);
                auto& to=data.busy[(r+d)&1023][i];
                auto& used=data.seen[d];
                Word take=pending&~to&~used;
                to|=take;
                pending^=take;
                used|=take;
                // Remove d only after all phases have used it.
                left.x[k]^=(w&-w)&-Word(used==Faces::all);
                if((r<65536 || d<=D) && take)report(d,b,take);
                if(!pending)break;
            }
            if(!pending)break;
        }
    }
    return left;
}

#ifndef ZUSHI_WIDE_EXTENSION
void run_wide(){
    auto low_start=low.to_config();
    install();
    for(int r=0;r<length;++r){
        if(!(r % (1<<26))){
            std::printf("offset %d\n",r);
            std::fflush(stdout);
        }
        auto a=initial_choices(r);
        low.step(r,a,[](int,int){});
        if(r<65536)for(auto& row:selected)std::fill_n(row,upper,Word(0));
        auto left=choose(r,a,[&](int d,int b,Word raw){
            if(r<65536)selected[b-cut][d]=raw;
            if(unsigned(d-start_gap)<=unsigned(D-start_gap))results[d].see(r,b,raw);
        });
        if(r<65536)compare_row(r,a,left,naive,selected);
        for(int k=1;k<=2;++k){
            Word w=left.x[k]&require[r%block][k];
            for(;w;w&=w-1){
                int d=64*k+std::countr_zero(w);
                if(d>=start_gap)results[d].skip(Faces::all^high_faces.seen[d]);
            }
        }
    }
    assert(low_start==low.to_config());
    states[0]=states[cycle];
    high_faces.check(states);
    std::puts("lower period verified and phases connected");
}

#endif
void show(){
    for(int d=start_gap;d<=D;++d){
        const Stats& x=results[d];
        assert(x.peak[1]>=cut);
        std::printf("gap %d early %d missing %lld steady %d count %lld missing %lld half %d start %lld\n",
                d,x.peak[0],x.left[0],x.peak[1],x.peaks[x.peak[1]],x.left[1],
                x.half_first==upper?0:x.half_first,x.last_difference+1);
    }
}
} // namespace

#ifndef ZUSHI_WIDE_EXTENSION
int main(){
    prepare();
    std::puts("initial and lower states ready");
    std::fflush(stdout);
    load_seeds(cut,second,lower_repeats);
    load_seeds(second,third,2*lower_repeats);
    std::cin>>std::dec>>stop;
    assert(std::cin && third<stop && stop<=upper);
    load_seeds(third,stop,copies);
    std::string unused;
    assert(!(std::cin>>unused) && std::cin.eof());
    run_wide();
    show();
}
#endif
