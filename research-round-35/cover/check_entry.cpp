// Entry.md. A path through S,T ending at an ordinary or special pair.
#define main verify_closure
#include "check_all.cpp"
#undef main

namespace {
using Tables=Family<Table>;

// In these extra rules neither mark restricts a product.
Tables gather(initializer_list<Single> kinds) {
    Tables f;
    for(auto k:kinds)for(const auto& row:single)
        for(const auto& a:row[k].members){
            Table t=a.t;
            t.q_used=0;
            f.store(t,0);
        }
    assert(!f.members.empty());
    return f;
}

void entry_bound() {
    const auto left=gather({Z}), right=gather({A,White});
    const auto white_children=gather({Z,E,Black,BarePair,SpecialPair});
    const auto other=gather({A,B,F,E,White,Black,SpecialPair});
    const auto g0=gather({G}), t0=gather({T});
    const auto bare=leaf(false,false), occupied=leaf(true,false);
    Tables end=gather({H}), first=gather({A,F,SpecialPair}), gp,tp,ep;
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
        join(end,old_end,white_children);
        join(first,left,right);
        join(first,left,end);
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
    assert(!step(-1));
    for(auto f:{&tp,&ep}) {
        assert(!f->members.empty());
        for(const auto& a:f->members)assert(a.t[W]>=0);
    }
    cout<<"extended H, entries, G+, T+, E+ "<<end.members.size()<<" "
        <<first.members.size()<<" "<<gp.members.size()<<" "<<tp.members.size()
        <<" "<<ep.members.size()<<", products "<<products<<'\n';
}
}  // namespace

int main() {
    if(verify_closure()!=0)return 1;
    entry_bound();
    return 0;
}
