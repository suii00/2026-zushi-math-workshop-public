// SwitchArmSweep.md. The only nonalternating configuration on a
// connector path with an internal perfect matching has a central BB.
#define CHECK_EVEN_ARM_SWEEP
#include "check_even_arm_sweep.cpp"

namespace switch_arm_sweep {
using namespace even_arm_sweep;

struct Mixed: Even {
    // An equal-side cut cannot use a reservation across the cut.
    static Virt strip(Virt x){
        for(int i=0;i<N;i++)if(i/D>=W||i%D>=W)x.down.cells[i]=none;
        return x;
    }
    void test_cut(const string& label,const Ends& a,const Ends& b){
        int bad=0;
        auto left=a,right=b;
        for(auto& x:left)x=strip(x);
        for(auto& x:right)x=strip(x);
        for(auto& x:left)for(auto& y:right)bad+=!plain(x,y);
        cout<<label<<" "<<a.size()<<" "<<b.size()<<" cuts "<<a.size()*b.size()
            <<" bad "<<bad<<endl;
        check(!bad&&!a.empty()&&!b.empty());
    }

    // An arm ending at the A neighbour of a B in W. A reservation
    // along this last matched edge can earn the exchange bonus.
    Ends exchange(Ends a){
        for(auto& x:a)for(auto t:{&x.up,&x.down}){
            check(t->tag==A);
            t->tag=X;
            bonus(*t);
            t->tag=A;
        }
        auto keep_b=ordinary[B];
        ordinary[B]=ordinary[A];
        auto out=extend_one(B,a);
        ordinary[B]=keep_b;
        return out;
    }

    // Attach a designated neighbour and an incoming A arm at B.
    // Discard an input after the full table alone passes every
    // possible opposite context. Otherwise use both tables.
    void marked_cut(const string& label,const Ends& a,const Ends& b){
        check(!a.empty()&&!b.empty());
        auto ids=full(a);
        set<int> incoming(ids.begin(),ids.end());
        for(auto& t:ordinary[B])for(int i:t)check(!incoming.count(i));
        auto lists=loose(ids,B);
        Kids all,good;
        for(int i:anchors)for(auto& t:lists)adds(all,B,prepend(i,t));
        auto opposite=b;
        for(auto& u:opposite)u=strip(u);
        auto ok=[&](const Virt& u){
            return all_of(opposite.begin(),opposite.end(),[&](auto& v){return plain(u,v);});
        };
        for(int i:all){
            Virt u;u.up=T[i];
            if(ok(u))good.push_back(i);
        }
        int cases=0,redo=0,bad=0;
        auto examine=[&](int i,const Kids& t,const Virt* x){
            ++cases;
            auto g=prepend(i,t);
            auto trial=good;
            adds(trial,B,g);
            if(trial==good)return;
            ++redo;
            auto u=make<true>(B,g);
            if(x)reroot(u,*x,i);
            bad+=!ok(strip(u));
        };
        for(auto& t:lists){
            if(t.size()==1&&incoming.count(t[0]))continue;
            for(int i:anchors)examine(i,t,nullptr);
        }
        // Exactly the arm and the designated child remain. Recover
        // the joint opening witness of the arm before weakening it.
        for(auto& x:a){
            auto h=x.up;h.decomp.clear();int j=save(h);
            for(int i:anchors)examine(i,{j},&x);
        }
        cout<<label<<" "<<a.size()<<" "<<b.size()<<" safe "<<good.size()<<"/"<<all.size()
            <<" cases "<<cases<<" redo "<<redo<<" bad "<<bad<<endl;
        check(cases>0&&bad==0);
    }
    static Ends merge(Ends a,const Ends& b){
        for(auto& h:b)keep(a,h);
        return a;
    }
    void run(){
        auto l=seeds();
        init();
        auto ids=right(0),fork=right(1);
        for(int i:fork)retain(ids,clip(T[i]));
        auto r=wrap(ids);
        auto first=pair_step(A,l);
        auto even_l=closure(A,first);
        auto even_r=closure(A,pair_step(A,r));
        auto odd_l=extend_one(A,even_l);
        auto odd_r=extend_one(A,even_r);
        auto long_r=extend_one(B,odd_r);
        test_cut("short left",first,long_r);

        // Only y is marked on the path. On the fork y is always
        // marked. Separate a nonleaf marker at y on the path.
        Kids y,nonleaf;
        auto arms=loose(bare_ids,B);
        for(int i:anchors)if(T[i].gain()==none)
            for(auto& t:arms)adds(nonleaf,B,prepend(i,t));
        auto short_ids=extra_b(nonleaf);
        for(int i:fork)retain(short_ids,clip(T[i]));
        test_cut("short right",even_l,pair_step(A,wrap(short_ids)));

        for(int i:anchors)for(auto& t:arms)adds(y,B,prepend(i,t));
        auto short_odd=extend_one(A,wrap(extra_b(y)));
        auto all_odd=merge(odd_r,extend_one(A,r));
        auto right_w=exchange(all_odd);
        marked_cut("right marked",merge(odd_r,short_odd),even_l);
        marked_cut("left marked",odd_l,right_w);
    }
};
}

#ifndef CHECK_SWITCH_ARM_SWEEP
int main(){
    induction();
    switch_arm_sweep::Mixed u;
    u.run();
}
#endif
