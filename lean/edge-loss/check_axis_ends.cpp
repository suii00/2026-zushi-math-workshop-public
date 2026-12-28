// AxisEnds.md. The central ends of both arms are internally
// matched. The prefix before a terminal pair can be arbitrary.
#define CHECK_PIVOT_ARM_SWEEP
#include "check_pivot_arm_sweep.cpp"

namespace axis_ends {
using namespace pivot_arm_sweep;

struct Axis:Pivot {
    // Keep full-only witnesses except for one of the EB labels.
    // Whenever those retained labels are insufficient, reconstruct
    // the last EB with a joint opening. The index affects efficiency
    // and success of the final checks, not soundness.
    Ends recover(const Ends& l){
        Kids safe=eb;
        check(safe.size()==19);
        safe.erase(safe.begin()+16);
        auto e=wrap(safe);
        int total=0,redo=0;
        all(B,incoming(B),true,[&](const Kids& g){
            ++total;
            auto trial=safe;
            adds(trial,B,g);
            if(trial==safe)return;
            ++redo;
            keep(e,make<true>(B,g));
        });
        auto internal=extend_one(B,wrap(half[A]));
        auto before=merge(merge(l,internal),e);
        auto b=pair_step(A,before);
        cout<<"recover "<<total<<" redo "<<redo<<" external "<<e.size()
            <<" internal "<<internal.size()<<" terminal "<<b.size()<<endl;
        return b;
    }
    void run(){
        auto l=seeds();
        init();
        solve(l);
        auto b=pair_step(A,wrap(complete[B]));
        auto a=merge(pair_step(B,wrap(complete[B])),pair_step(B,joint_a()));
        auto odd=closure(B,pair_step(B,bare_a(l)));
        a=merge(a,odd);
        cout<<"arm A "<<a.size()<<" B "<<b.size()<<" odd "<<odd.size()<<endl;
        marked_cut("path BB",b,extend_one(B,b));
        marked_cut("path BA",b,extend_one(B,a));

        // Both arms end at B: designate both x and y. Their
        // designated targets may coincide.
        auto t=loose(full(b),B);
        test_cut("fork shared",wrap(shared_fork(t)),b);
        test_cut("fork distinct",wrap(distinct(true,t)),b);

        // Opposite terminal colours: only y needs a marker.
        auto strong=recover(l);
        anchors=full(marked);
        marked_cut("fork AB",a,strong);
    }
};
}

#ifndef CHECK_AXIS_ENDS
int main(){
    induction();
    axis_ends::Axis u;
    u.run();
}
#endif
