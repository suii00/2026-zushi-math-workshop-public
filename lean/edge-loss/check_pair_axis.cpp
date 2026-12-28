// PairAxis.md. Two even arms at a middle pair. For one arm the
// endpoint at the pair lies outside the independent set.
#define CHECK_SWITCH_ARM_SWEEP
#include "check_switch_arm_sweep.cpp"

namespace pair_axis {
using namespace switch_arm_sweep;

struct Axis: Mixed {
    void run_axis(){
        auto base=seeds();
        init();
        // From the outer pairs towards the middle. Each end-B arm
        // consists of AB blocks only.
        auto b=closure(A,pair_step(A,base));
        auto a=closure(B,pair_step(B,base));
        auto once=pair_step(B,b);

        // More than one BA block after a change of direction:
        // designate an outside neighbour at the B of the switch.
        auto lists=loose(full(b),B);
        Kids first;
        for(int i:anchors)for(auto& t:lists)adds(first,B,prepend(i,t));
        auto tail=closure(B,extend_one(A,wrap(first)));
        auto right=extend_one(B,b);
        for(auto* h:{&a,&once,&tail})right=merge(right,extend_one(B,*h));
        cout<<"path arms "<<b.size()<<" "<<a.size()<<" "<<once.size()
            <<" initial "<<first.size()<<" tail "<<tail.size()
            <<" merged "<<right.size()<<endl;
        marked_cut("path",b,right);

        // On a fork there is no need for a marker at the switch.
        // Only the dangling partner has a designated branch.
        auto plain_a=merge(a,closure(B,once));
        cout<<"fork arms "<<plain_a.size()<<" "<<b.size()<<endl;
        anchors=full(marked);
        marked_cut("fork A",plain_a,b);
        marked_cut("fork B",b,b);
    }
};
}

#ifndef CHECK_PAIR_AXIS
int main(){
    induction();
    pair_axis::Axis u;
    u.run_axis();
}
#endif
