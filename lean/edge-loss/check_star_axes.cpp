// StarAxes.md. Three arms at a vertex outside all three
// exceptional pairs. Reserve a cut at one complete B-ending arm.
#define CHECK_OUTER_ARM_SWEEP
#include "check_outer_arm_sweep.cpp"

namespace star_axes {
using namespace outer_arm_sweep;

struct Three:Any {
    void cut(int q,const Ends& first,const Ends& second,const Ends& last){
        auto a=full(first),b=full(second);
        auto all_inputs=[&](auto each){
            for(int i:a)for(int j:b)for(auto& t:ordinary[q])
                each(prepend(i,prepend(j,t)));
        };
        auto ok=[&](const Virt& x){
            return all_of(last.begin(),last.end(),[&](auto& y){return fits(x,y);});
        };
        Kids ids,good;
        all_inputs([&](const Kids& g){adds(ids,q,g);});
        for(int h:ids)if(ok(blank(h)))good.push_back(h);
        int total=0,redo=0,bad=0;
        all_inputs([&](const Kids& g){
            ++total;
            auto trial=good;
            adds(trial,q,g);
            if(trial==good)return;
            ++redo;
            bad+=!ok(make<true>(q,g));
        });
        cout<<"centre "<<name(q)<<" arms "<<a.size()<<" "<<b.size()
            <<" opposite "<<last.size()<<" safe "<<good.size()<<"/"<<ids.size()
            <<" inputs "<<total<<" redo "<<redo<<" bad "<<bad<<endl;
        check(total>0&&!last.empty()&&!bad);
    }
    void run(){
        auto l=seeds();
        init();
        auto b=closure(A,pair_step(A,l));
        auto a=closure(B,pair_step(B,l));
        auto once=pair_step(B,b);
        Kids ids;
        auto lists=loose(full(b),B);
        for(int i:anchors)for(auto& t:lists)adds(ids,B,prepend(i,t));
        auto tail=closure(B,extend_one(A,wrap(ids)));
        a=merge(a,merge(once,tail));
        auto last_a=extend_one(A,b);
        auto last_b=merge(extend_one(B,b),extend_one(B,a));
        cout<<"even A "<<a.size()<<" B "<<b.size()
            <<" odd A "<<last_a.size()<<" B "<<last_b.size()<<endl;
        cut(A,b,b,b);
        cut(A,last_b,b,b);
        cut(B,last_a,b,b);
        cut(B,last_a,a,b);
    }
};
}

#ifndef CHECK_STAR_AXES
int main(){
    induction();
    star_axes::Three u;
    u.run();
}
#endif
