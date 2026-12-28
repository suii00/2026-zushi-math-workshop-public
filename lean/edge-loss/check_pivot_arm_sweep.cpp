// PivotArmSweep.md. Adjacent exceptional pairs. Break the
// connector path at its last external mate or at a change AB BA.
#define CHECK_OUTER_ARM_SWEEP
#include "check_outer_arm_sweep.cpp"

namespace pivot_arm_sweep {
using namespace outer_arm_sweep;

struct Pivot:Any {
    Kids start,ab,eb;
    static Kids cat(Kids x,const Kids& y){
        x.insert(x.end(),y.begin(),y.end());return x;
    }
    void append(Kids& out,int q,const Kids& arms,const Kids& required={}){
        if(required.empty())all(q,arms,false,[&](const auto& g){adds(out,q,g);});
        else for(int i:arms)for(int m:required)for(auto& t:ordinary[q])
            adds(out,q,prepend(m,prepend(i,t)));
    }

    // AB followed by BA: the first B of BA gets a designated
    // neighbour. This rule is needed only on the left of the cut.
    void solve(const Ends& l){
        start=full(l);auto& a=complete[A];
        set<int> used[3],mid[2];
        for(int n=0;;n++){
            const auto old_a=a,old_ab=ab,old_eb=eb;
            auto s=cat(start,eb),x=ab,u=a;
            erase_if(s,[&](int i){return !used[0].insert(i).second;});
            erase_if(x,[&](int i){return !used[1].insert(i).second;});
            erase_if(u,[&](int i){return !used[2].insert(i).second;});
            append(a,A,cat(x,s),mate[A]);
            append(half[A],A,cat(x,s));
            append(eb,B,cat(u,cat(x,s)),mate[B]);
            append(half[B],B,cat(s,u));
            append(half[B],B,x,anchors);
            auto ha=half[A],hb=half[B];
            erase_if(ha,[&](int i){return !mid[A].insert(i).second;});
            erase_if(hb,[&](int i){return !mid[B].insert(i).second;});
            append(ab,B,ha);append(a,A,hb);
            if(a==old_a && ab==old_ab && eb==old_eb){
                complete[B]=ab;
                for(int i:cat(start,eb))retain(complete[B],clip(T[i]));
                cout<<"prefix "<<n+1<<" A "<<a.size()<<" AB "<<ab.size()
                    <<" EB "<<eb.size()<<" B "<<complete[B].size()
                    <<" half "<<half[A].size()<<" "<<half[B].size()<<endl;
                return;
            }
        }
    }

    // A complete prefix ending at A is an external A or it
    // ends with a run BA ... BA. Recover joint openings along that run.
    Ends joint_a(){
        Kids e,h;
        append(e,A,complete[B],mate[A]);
        append(h,B,cat(start,eb));
        append(h,B,ab,anchors);
        auto initial=wrap(e);
        for(auto& z:initial)z.down.tag=A;
        auto seeds_a=merge(initial,extend_one(A,wrap(h)));
        cout<<"start A "<<e.size()<<" first B "<<h.size()<<" seed "<<seeds_a.size()<<endl;
        return closure(B,seeds_a);
    }

    // At an external B, test the cut towards the right, then
    // the cut towards the left, using also the refined arms if needed.
    void last(int prev,const Ends& right,const Ends& refined={}){
        constexpr int q=B;
        auto& a=complete[prev];
        Kids ids,good;
        all(q,a,true,[&](const Kids& g){adds(ids,q,g);});
        for(int i:ids){
            auto x=blank(i);
            if(all_of(right.begin(),right.end(),[&](auto& y){return fits(x,y);}))
                good.push_back(i);
        }
        cout<<"test "<<name(prev)<<name(q)<<" right "<<right.size()
            <<" good "<<good.size()<<"/"<<ids.size()<<endl;
        map<int,vector<Failure>> failures;
        int count=0,redo=0,miss=0;
        for(int i:a)for(int m:mate[q])for(auto& t:ordinary[q]){
            ++count;
            auto g=prepend(m,prepend(i,t));
            Kids trial=good;
            adds(trial,q,g);
            if(trial==good)continue;
            ++redo;
            auto z=make<true>(q,g);
            for(int r=0;r<int(right.size());r++)if(!fits(z,right[r])){
                auto h=right[r].up;h.decomp.clear();
                auto v=make<true>(q,prepend(m,prepend(save(h),t)));
                if(t.empty())reroot(v,right[r],m);
                if(fits(blank(i),v))continue;
                failures[i].push_back({m,r,t,v});
                ++miss;
            }
        }
        cout<<"inputs "<<count<<" redo "<<redo<<" unresolved "<<miss<<endl;
        if(!miss)return;
        Kids safe;
        for(int i:a)if(!failures.count(i))safe.push_back(i);

        check(prev==A&&!refined.empty());
        int redo2=0,miss2=0;
        for(auto& z:refined){
            if(any_of(safe.begin(),safe.end(),[&](int i){return z.up.above(T[i]);}))continue;
            ++redo2;
            auto h=z.up;h.decomp.clear();
            int p=save(h);
            bool done=false;
            for(auto& [i,list]:failures)if(z.up.above(T[i])){
                bool ok=true;
                for(auto& f:list)if(!fits(z,f.shifted)){
                    auto v=make<true>(q,prepend(f.m,prepend(p,f.t)));
                    if(f.t.empty())reroot(v,z,f.m);
                    if(!fits(v,right[f.r])){ok=false;break;}
                }
                if(ok){done=true;break;}
            }
            miss2+=!done;
        }
        cout<<"refined "<<refined.size()<<" redo "<<redo2<<" bad "<<miss2<<endl;
        check(!miss2);
    }

    void run(){
        auto l=seeds();
        init();
        solve(l);
        auto path=extend_one(B,extend_one(B,l));
        auto fork=join(B,full(bare),l);
        auto r=merge(path,fork);
        auto first=pair_step(A,r);
        auto more=closure(A,first);
        auto left=extend_one(B,wrap(half[A]));
        test_cut("switch one",left,first);
        marked_cut("switch long",extend_one(A,more),left);
        auto a=joint_a();
        last(A,merge(r,more),a);
        auto other=closure(B,pair_step(B,wrap(marked_cluster())));
        last(A,other,a);
        last(B,other);
    }
};
}

#ifndef CHECK_PIVOT_ARM_SWEEP
int main(){
    induction();
    pivot_arm_sweep::Pivot u;
    u.run();
}
#endif
