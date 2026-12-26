// Arbitrarily many edges from p to the cactus. See ContactSets.md.
#define main check_contact_program
#include "check_tricyclic_contact.cpp"
#undef main

namespace {
// h=0. In the one case where the two constructions need the
// same input table at q, perform the product separately for each q.
void bare_p(const Family &f,Family &out) {
    const auto e=leaf();
    size_t products=0;
    for (const auto &q : f) if (!q.t) {
        Family left,right;
        const auto y=paid(q);
        for (const auto &s : f) {
            if (!s.t) add_ac(left,lift_B(two_orders(e,s,y),0));
            if (many(s)) {
                auto h=lift_B(merge_at_root(q,s),0);
                add_ac(right,lift_B(merge_at_root(e,h),0));
            }
        }
        products+=left.size()*right.size();
        for (const auto &a : left) for (const auto &b : right)
            add_ac(out,max_v(a,b,1));
    }
    cout << "correlated " << products << " profiles " << out.size() << '\n';
}

// For a single q, h=0 and r=0, use the two specified contacts.
Family single_q(const Family &f) {
    Family base,right,inner;
    const auto e=leaf();
    for (const auto &u : f) {
        add_ac(right,paid(u));
        if (u.t && many(u)) add_ac(base,merge_at_root(e,u));
    }
    for (const auto &z : base) {
        add_ac(inner,lift_B(z,0));
        for (const auto &u : right)
            add_ac(inner,shift_v(merge_at_root(z,u),u.t));
    }
    add_ac(inner,cycle(e,e));
    return inner;
}

// For each group we allow unrelated representatives of the two cuts.
Family optional_q(const Family &f) {
    Family result;
    bare_p(f,result);
    auto one=single_q(f);
    int groups=0;
    for (int kind : {0,1,2}) for (int r : {0,1}) if (kind || !r) {
        Family ps,rs;
        for (const auto &p : f) if ((many(p) ? p.t : 2)==kind) {
            add_ac(ps,p);
            for (const auto &s : f) if (many(s) && (!r || !s.t))
                add_ac(rs,merge_at_root(p,s));
        }
        for (int type : {0,1,2}) {
            if (kind==2 && r && !type) continue;
            ++groups;
            Family qs,direct,via,inner;
            for (const auto &q : f) if ((many(q) ? q.t : 2)==type) add_ac(qs,q);
            for (const auto &a : rs) for (const auto &q : qs) {
                auto z=lift_B(merge_at_root(a,paid(q)),(q.t ? 1 : a.t)-r);
                z.t=r;
                add_ac(direct,z);
            }
            if (type==2 && !r) inner=one;
            else for (const auto &q : qs) for (const auto &s : f) if (many(s)) {
                auto h=merge_at_root(q,s);
                add_ac(inner,lift_B(h,h.t));
            }
            for (const auto &p : ps) for (const auto &h : inner)
                add_ac(via,lift_B(merge_at_root(p,h),p.t-r));
            for (const auto &a : direct) for (const auto &b : via)
                add_ac(result,max_v(a,b,r));
        }
    }
    cout << "other groups " << groups << " all optional " << result.size() << '\n';
    return result;
}
} // namespace

int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    auto a=optional_q(f);
    auto b=require_q(f);
    return stems(f,a,b) ? 0 : 1;
}
