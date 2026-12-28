// ExposedPair.md. At least one arm can be exposed up to the
// central pair. Both last edges belong to the matching.
#define CHECK_PIVOT_ARM_SWEEP
#include "check_pivot_arm_sweep.cpp"

namespace exposed_pair {
using namespace pivot_arm_sweep;

struct Join: Pivot {
    void fork(const Ends& a,const Ends& u){
        auto h=full(a),m=full(marked);
        Kids ids,good;
        auto inputs=[&](auto examine){
            for(int i:h)for(int j:m)for(auto& t:ordinary[B])
                examine(prepend(i,prepend(j,t)));
        };
        inputs([&](const Kids& g){adds(ids,B,g);});
        auto works=[&](const Virt& x){
            return all_of(u.begin(),u.end(),[&](auto& y){return fits(x,y);});
        };
        for(int i:ids)if(works(blank(i)))good.push_back(i);
        int total=0,redo=0,bad=0;
        inputs([&](const Kids& g){
            ++total;
            auto trial=good;
            adds(trial,B,g);
            if(trial==good)return;
            ++redo;
            if(!works(make<true>(B,g)))++bad;
        });
        cout<<"fork safe "<<good.size()<<"/"<<ids.size()<<" inputs "<<total
            <<" redo "<<redo<<" bad "<<bad<<endl;
        check(!bad&&total&&!u.empty());
    }
    void run(){
        auto l=seeds();
        init();
        solve(l);
        auto odd=bare_a(step(B,cyc(l)));
        auto a=merge(pair_step(B,wrap(complete[B])),pair_step(B,joint_a()));
        a=merge(a,closure(B,pair_step(B,bare_a(l))));
        cout<<"odd "<<odd.size()<<" other A "<<a.size()<<endl;
        fork(a,odd);
        marked_cut("path y marker",a,extend_one(B,odd));
        marked_cut("path x marker y exchange",odd,exchange(a));
    }
};
}

#ifndef CHECK_EXPOSED_PAIR
int main(){
    induction();
    exposed_pair::Join u;
    u.run();
}
#endif
