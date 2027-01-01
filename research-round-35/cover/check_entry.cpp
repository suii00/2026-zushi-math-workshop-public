// Entry.md and Forced.md. Follow one path through S,T to a specified vertex.
#define main verify_closure
#include "check_all.cpp"
#undef main

namespace {
using Tables=Family<Table>;

// An exposed vertex cannot have a child reached by an alternating path.
Tables gather(initializer_list<Single> kinds,bool unmarked=false) {
    Tables f;
    for(auto k:kinds)for(int bit=0;bit<=(unmarked?0:1);++bit)
        for(const auto& a:single[bit][k].members){
            Table t=a.t;
            t.q_used=0;
            f.store(t,0);
        }
    assert(!f.members.empty());
    return f;
}

void entry_bound(bool exposed) {
    const auto left=gather({Z});
    const auto right=exposed?gather({B,F},true):gather({A,White});
    const auto children=exposed?gather({A,B,F,E,SpecialPair},true)
                               :gather({Z,E,Black,BarePair,SpecialPair});
    const auto other=gather({A,B,F,E,White,Black,SpecialPair});
    const auto g0=gather({G}), t0=gather({T});
    const auto bare=leaf(false,false), occupied=leaf(true,false);
    Tables end,first,gp,tp,ep;
    if(exposed) {
        Table v;
        v.fill(missing);
        v[0]=v[3]=-2;
        v[1]=2;
        clip(v);
        end.store(v,0);
    } else {
        end=gather({H});
        first=gather({A,F,SpecialPair});
    }
    Count products=0;
    auto step=[&](int gen) {
        bool changed=false;
        auto save=[&](Tables& f,Table t) {
            if(gen<0)add_count(products);
            t.q_used=0;
            round_table(t,0);
            changed|=f.store(t,gen);
        };
        auto join=[&](Tables& f,const Tables& a,const Tables& b) {
            for(const auto& x:a.members)for(const auto& y:b.members)
                save(f,combine(x.t,y.t));
        };
        // Keep a snapshot for rules which can change their own inputs.
        const Tables old_end=end, old_gp=gp;
        join(end,old_end,children);
        if(exposed) {
            // Attach the chosen black neighbor last.
            join(first,end,right);
        } else {
            join(first,left,right);
            join(first,left,end);
        }
        join(gp,g0,first);
        join(gp,old_gp,other);
        join(tp,t0,old_gp);
        join(ep,old_gp,t0);
        join(ep,g0,tp);
        join(gp,g0,tp);
        join(gp,g0,ep);
        // Match a distinguished T child only when it is the sole T child.
        for(const auto& row:paired)for(const auto& a:row[II].members)
            for(const auto& b:old_gp.members) {
                auto p=a.t.append(b.t);
                round_choice(p,1);
                save(gp,p.close(bare,occupied,0,4));
            }
        return changed;
    };
    for(int gen=1;step(gen);++gen)assert(gen<40);
#ifdef AUDIT_ENTRY
    audit=true;
#endif
    assert(!step(-1));
#ifdef AUDIT_ENTRY
    audit=false;
#endif
    assert(words[1]=="D" && words[2]=="U" && words[7]=="UC");
    assert(slots[0]==make_pair(1,2) && slots[2]==make_pair(1,7));
    for(auto f:{&tp,&ep}) {
        assert(!f->members.empty());
        for(const auto& a:f->members)assert(a.t[W]>=0 && a.t[W+2]>=0);
    }
    cout<<(exposed?"exposed":"extended H")<<", entries, G+, T+, E+ "
        <<end.members.size()<<" "
        <<first.members.size()<<" "<<gp.members.size()<<" "<<tp.members.size()
        <<" "<<ep.members.size()<<", products "<<products<<'\n';
}
}  // namespace

int main() {
    if(verify_closure()!=0)return 1;
    entry_bound(false);
#ifdef FORCED_ENTRY
    entry_bound(true);
#endif
    return 0;
}
