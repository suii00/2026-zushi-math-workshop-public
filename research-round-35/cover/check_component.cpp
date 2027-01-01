// Component.md. Normalize the contribution of a specified component
// to zero in the D,U column, leaving all its other columns unavailable.
#define main verify_closure
#include "check_all.cpp"
#undef main

namespace {
using Tables=Family<Table>;
Tables collect(initializer_list<Single> kinds) {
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

void component_bound() {
    const auto other=collect({A,B,F,E,White,Black,SpecialPair});
    const auto g0=collect({G}), t0=collect({T});
    const auto bare=leaf(false,false), occupied=leaf(true,false);
    Tables first,gp,tp,ep;
    Table x;
    x.fill(missing);
    assert(slots[0]==make_pair(1,2) && words[1]=="D" && words[2]=="U");
    x[W]=0;
    first.store(x,0);
    Count checked=0;
    auto step=[&](int gen) {
        bool changed=false;
        auto save=[&](Tables& f,Table t) {
            if(gen<0)add_count(checked);
            t.q_used=0;
            round_table(t,0);
            changed|=f.store(t,gen);
        };
        auto join=[&](Tables& f,const Tables& a,const Tables& b) {
            for(const auto& p:a.members)for(const auto& q:b.members)
                save(f,combine(p.t,q.t));
        };
        const Tables old_gp=gp;
        join(gp,g0,first);
        join(gp,old_gp,other);
        join(tp,t0,old_gp);
        join(ep,old_gp,t0);
        join(ep,g0,tp);
        join(gp,g0,tp);
        join(gp,g0,ep);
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
    assert(!tp.members.empty());
    for(const auto& a:tp.members)assert(a.t[W]>=0);
    cout<<"component G+, T+, E+ "<<gp.members.size()<<" "<<tp.members.size()
        <<" "<<ep.members.size()<<", products "<<checked<<'\n';
}
}  // namespace

int main() {
    if(verify_closure()!=0)return 1;
    component_bound();
    return 0;
}
