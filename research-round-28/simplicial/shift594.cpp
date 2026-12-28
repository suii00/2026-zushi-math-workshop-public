// Follow candidate phases and compare every pair of positions one cycle apart.
#ifdef NDEBUG
#error Assertions are required
#endif
#define ZUSHI_UPPER 595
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
constexpr Word half=(Word(1)<<cycle)-1;
constexpr long long start=H+3*T;
static_assert(cycle==16 || cycle==32);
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

// At the shifted seam only seventeen additional bits are specified.
// No convergence assumption is needed: every connection is checked.
constexpr int offset=1<<19, fourth=594;
constexpr int first_extra=41;
constexpr int alternate[]={
    267,87,85,326,232,286,261,84,87,146,283,288,216,85,237,127,247
};
struct Last {
    int phase=-1, moving=0, last=-1;
    static Word diff(Word x){return (x^(x>>cycle))&half;}
    bool bit(Word x)const{return phase>=0 && ((diff(x)>>phase)&1);}
    int distance(int b)const{
        int count=0;
        for(const auto& row:high_faces.busy)count+=bit(row[b-cut]);
        return count;
    }
    void setup(int b){
        Word changed=0;
        for(const auto& row:high_faces.busy)changed|=diff(row[b-cut]);
        if(changed)phase=std::bit_width(changed)-1;
        moving=distance(b);
        std::printf("seam %d mask %llx phase %d distance %d\n",
                b,(unsigned long long)changed,phase,moving);
    }
    void before(int b,int r){
        if(moving)last=r;
        moving-=bit(high_faces.busy[r&1023][b-cut]);
    }
    void add(int b,int r,int d,Word mask){
        if(bit(mask))
            moving+=bit(high_faces.busy[(r+d)&1023][b-cut])?1:-1;
    }
} ends[upper]{};

void begin_shift(){
    int j=first_extra;
    for(int i:alternate){
        assert(0<=i && i<fourth && j<copies);
        high_faces.busy[(offset+i)&1023][fourth-cut]^=Word(1)<<j;
        ++j;
    }
    states={};
    for(int b=cut;b<upper;++b){
        for(int i=0;i<1024;++i){
            Word w=high_faces.busy[(offset+i)&1023][b-cut];
            if(i>=b)assert(!w);
            for(;w;w&=w-1)states[std::countr_zero(w)][b-cut].put(i);
        }
        if(b>=third)ends[b].setup(b);
    }
    for(int i=0;i<1024;++i){
        for(int b=cut;b<fourth;++b){
            Word w=high_faces.busy[i][b-cut];
            assert(!(Last::diff(w)>>9));
        }
    }
    assert(ends[fourth].phase==25 && ends[fourth].moving==1);
    naive=states;
}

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
    high_faces.setup(states);
    naive=states;
}

void run_wide(){
    decltype(low.to_config()) low_start{};
    install();
    for(int r=0;r<length+offset;++r){
        if(!(r % (1<<26))){
            std::printf("offset %d\n",r);
            std::fflush(stdout);
        }
        if(r==offset){
            low_start=low.to_config();
            begin_shift();
        }
        if(r>=offset){
            for(int b=third;b<upper;++b){
                auto& end=ends[b];
                if(!((r-offset)%(1<<26)))assert(end.moving==end.distance(b));
                end.before(b,r);
            }
        }
        bool check=r<65536 || unsigned(r-offset)<65536;
        auto a=initial_choices(r);
        low.step(r,a,[](int,int){});
        if(check)for(auto& row:selected)std::fill_n(row,upper,Word(0));
        auto left=high_faces.select(r,a,[&](int d,int b,Word raw){
            if(check)selected[b-cut][d]=raw;
            if(r<offset)return;
            if(b>=third)ends[b].add(b,r,d,raw);
            if(unsigned(d-start_gap)<=unsigned(D-start_gap))results[d].see(r,b,raw);
        });
        if(check)compare_row(r,a,left,naive,selected);
        if(r<offset)continue;
        for(int k=1;k<=2;++k){
            Word w=left.x[k]&require[r%block][k];
            for(;w;w&=w-1){
                int d=64*k+std::countr_zero(w);
                if(d>=start_gap)results[d].skip(high_faces.unfilled(r,d));
            }
        }
    }
    assert(low_start==low.to_config());
    states[0]=states[cycle];
    high_faces.check(states);
    for(int b=third;b<upper;++b){
        auto& end=ends[b];
        assert(end.moving==end.distance(b) && !end.moving);
        std::printf("height %d phase %d next offset %d first %lld\n",
                b,end.phase,end.last+1,
                end.phase<0?0:start+1LL*end.phase*length+end.last+1);
    }
    std::puts("lower period verified and phases connected");
}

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

int main(){
    prepare();
    std::puts("initial and lower states ready");
    std::fflush(stdout);
    load_seeds(cut,second,lower_repeats);
    load_seeds(second,third,2*lower_repeats);
    load_seeds(third,upper,copies);
    std::string unused;
    assert(!(std::cin>>unused) && std::cin.eof());
    run_wide();
    show();
}
