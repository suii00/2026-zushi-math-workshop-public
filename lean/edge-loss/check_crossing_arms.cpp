// CrossingArms.md. The two connectors nearest xy are matched
// to one another. The two outer connectors have external mates.
#define CHECK_INTERNAL_SPLIT
#include "check_internal_split.cpp"

namespace crossing_arms {
using namespace internal_split;
struct Cross: Internal {
    void run(){
        auto base=seeds(),t=extend(B,bare);
        Ends z[2];
        for(int q:{A,B})z[q]=external(q,full(base),{&base});
        // At b (in the target) keep the unmarked xy arm compulsory.
        // The incoming arm ends at a, outside the target.
        auto left=join(A,full(t),z[B]);
        for(int q:{A,B})pair_test("cross "+name(q),left,extend(B,z[q]),false);
    }
};
}
int main(){
    induction();
    crossing_arms::Cross v;
    v.run();
}
