// CN(6,2). Additional boundaries are hypotheses verified by a full cycle.
// Differences from the first phase, all verified by the transition.
#define ZUSHI_UPPER 526
namespace {
constexpr int copies=8;
struct Entry{int phase,height,index;};
constexpr Entry toggles[]={
    {1,516,104},
    {1,521,196},
    {1,521,198},
    {1,522,32},
    {1,522,100},
    {1,522,117},
    {1,523,148},
    {1,523,242},
    {1,524,100},
    {1,524,117},
    {1,524,119},
    {1,524,129},
    {1,524,137},
    {1,524,142},
    {1,524,161},
    {1,524,182},
    {1,524,237},
    {1,524,245},
    {1,524,247},
    {1,525,28},
    {1,525,30},
    {1,525,132},
    {1,525,136},
    {2,518,101},
    {2,520,98},
    {2,521,196},
    {2,521,198},
    {2,522,98},
    {2,522,100},
    {2,524,100},
    {2,524,237},
    {2,524,247},
    {2,525,124},
    {2,525,138},
    {3,516,104},
    {3,518,101},
    {3,521,196},
    {3,521,198},
    {3,522,100},
    {3,522,117},
    {3,523,148},
    {3,523,242},
    {3,524,100},
    {3,524,117},
    {3,524,119},
    {3,524,129},
    {3,524,137},
    {3,524,142},
    {3,524,161},
    {3,524,237},
    {3,524,245},
    {3,524,247},
    {3,525,30},
    {3,525,124},
    {3,525,132},
    {3,525,136},
    {4,524,247},
    {5,516,104},
    {5,521,196},
    {5,521,198},
    {5,522,32},
    {5,522,100},
    {5,522,117},
    {5,523,148},
    {5,523,242},
    {5,524,100},
    {5,524,117},
    {5,524,119},
    {5,524,129},
    {5,524,137},
    {5,524,142},
    {5,524,161},
    {5,524,237},
    {5,524,245},
    {5,524,247},
    {5,525,28},
    {5,525,30},
    {5,525,132},
    {5,525,136},
    {6,518,101},
    {6,520,98},
    {6,521,196},
    {6,521,198},
    {6,522,98},
    {6,522,100},
    {6,524,100},
    {6,524,247},
    {6,525,124},
    {6,525,138},
    {7,516,104},
    {7,518,101},
    {7,521,196},
    {7,521,198},
    {7,522,100},
    {7,522,117},
    {7,523,148},
    {7,523,242},
    {7,524,100},
    {7,524,117},
    {7,524,119},
    {7,524,129},
    {7,524,137},
    {7,524,142},
    {7,524,161},
    {7,524,245},
    {7,524,247},
    {7,525,30},
    {7,525,124},
    {7,525,132},
    {7,525,136},
};
} // namespace
#include "phase_kernel.hpp"

namespace {
// Repeat a short prefix to read the same phases at five different rows.
void observe(){
    static auto replay=low;
    static Faces sample;
    Faces::Bundle seed{};
    seed.fill(high_ring.to_config());
    for(auto [j,b,i]:toggles){
        assert(0<j && j<copies && cut<=b && b<upper && 0<=i && i<b);
        seed[j][b-cut].x[i/64]^=Word(1)<<(i%64);
    }
    sample.setup(seed);
    constexpr int last=205479;
    for(int r=0;r<=last;++r){
        if(r==0 || r==11 || r==2469 || r==16311 || r==last){
            bool present[256]{};
            for(int b=cut;b<=524;++b)for(int i=0;i<b;++i){
                Word mask=sample.busy[(r+i)&1023][b-cut];
                if(mask&1)mask^=255;
                assert(mask<256);
                present[mask]=true;
            }
            std::printf("columns %d",r);
            for(int i=1;i<256;++i)if(present[i])std::printf(" %d",i);
            std::puts("");
            std::fflush(stdout);
        }
        if(r==last)break;
        auto a=initial_choices(r);
        replay.step(r,a,[](int,int){});
        sample.select(r,a,[](int,int,Word){});
    }
}
} // namespace

int main(){
    prepare();
    observe();
    solve();
    output();
}
