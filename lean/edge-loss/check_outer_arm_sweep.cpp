// OuterArmSweep.md. Arbitrary prefixes of matching blocks.
// Retain the arm and any mandatory mate throughout list reduction.
#define CHECK_SWITCH_ARM_SWEEP
#include "check_switch_arm_sweep.cpp"

namespace outer_arm_sweep {
using namespace switch_arm_sweep;
using Whole=array<Kids,2>;

struct Any:Mixed {
    Whole complete,half;
    Kids incoming(int q){
        auto ids=complete[B];
        if(q==B)ids.insert(ids.end(),complete[A].begin(),complete[A].end());
        return ids;
    }

    template<class F>
    void all(int q,const Kids& ids,bool external,F test){
        for(int i:ids){
            if(external){
                for(int j:mate[q])for(auto& t:ordinary[q])
                    test(prepend(j,prepend(i,t)));
            }else{
                for(auto& t:ordinary[q])test(prepend(i,t));
            }
        }
    }
    void prefixes(const Ends& base){
        complete[B]=full(base);
        set<int> used[2],done[2];
        for(int n=0;;n++){
            auto old=complete;
            for(int q:{A,B}){
                auto a=incoming(q);
                erase_if(a,[&](int i){return !used[q].insert(i).second;});
                all(q,a,true,[&](const Kids& g){adds(complete[q],q,g);});
                all(q,a,false,[&](const Kids& g){adds(half[q],q,g);});
                Kids b=half[q];
                erase_if(b,[&](int i){return !done[q].insert(i).second;});
                all(1-q,b,false,[&](const Kids& g){adds(complete[1-q],1-q,g);});
            }
            if(complete==old){
                cout<<"prefix "<<n+1<<" full "<<complete[A].size()<<" "<<complete[B].size()
                    <<" half "<<half[A].size()<<" "<<half[B].size()<<endl;
                return;
            }
        }
    }
    Ends right_b(const Ends& base){
        auto path=extend_one(B,extend_one(B,base));
        auto fork=join(B,full(bare),base);
        auto r=merge(path,fork);
        auto s=closure(A,pair_step(A,r));
        cout<<"right "<<path.size()<<" "<<fork.size()<<" merged "<<r.size()
            <<" positive "<<s.size()<<endl;
        return merge(r,s);
    }

    static Virt blank(int i){
        Virt z;
        z.up=T[i];z.up.decomp.clear();
        z.down.tag=z.up.tag;
        return z;
    }

    // Put q between two arms. If it starts an edge with another
    // B, a reservation on that edge must be disallowed.
    static bool fits(const Virt& x,const Virt& y){
        if(x.up.tag==B&&y.up.tag==B)return plain(strip(x),strip(y));
        check(x.up.tag!=y.up.tag);
        return plain(x,y);
    }
    struct Failure{int m,r;Kids t;Virt shifted;};

    // Reconstruct the preceding vertex if the full-only prefix
    // description is too weak. Shift the cut or open through it.
    void final_cut(int prev,int q,const Ends& base,const Ends& right){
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
        int generated=0,again=0,bad=0;
        auto check_previous=[&](const Virt& z){
            for(int i:safe)if(z.up.above(T[i]))return;
            ++again;
            auto h=z.up;h.decomp.clear();
            int p=save(h);
            for(auto& [i,list]:failures)if(z.up.above(T[i])){
                bool ok=true;
                for(auto& f:list)if(!fits(z,f.shifted)){
                    auto v=make<true>(q,prepend(f.m,prepend(p,f.t)));
                    if(f.t.empty())reroot(v,z,f.m);
                    if(!fits(v,right[f.r])){ok=false;break;}
                }
                if(ok)return;
            }
            ++bad;
        };
        auto expand=[&](const Kids& g){
            ++generated;
            Kids trial=safe;
            adds(trial,prev,g);
            if(trial!=safe)check_previous(make<true>(prev,g));
        };
        if(prev==B)for(auto& z:base)check_previous(z);
        all(prev,half[1-prev],false,expand);
        all(prev,incoming(prev),true,expand);
        cout<<"previous "<<generated<<" expanded "<<again<<" bad "<<bad<<endl;
        check(!bad);
    }
    void run(){
        auto l=seeds();
        init();
        prefixes(l);
        auto r=right_b(l);
        final_cut(B,A,l,r);
        final_cut(B,B,l,r);
    }
};
}

#ifndef CHECK_OUTER_ARM_SWEEP
int main(){
    induction();
    outer_arm_sweep::Any u;
    u.run();
}
#endif
