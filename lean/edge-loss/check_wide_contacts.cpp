// Unrestricted contact sets when q can be omitted, and two decorated
// endpoints otherwise. See WideContacts.md.
#define main contact_program
#include "check_tricyclic_contact.cpp"
#undef main

namespace {
Family when_optional(const Family &f) {
    Family result, inner;
    const auto e = leaf(), u = paid(e);
    for (const auto &s : f) if (many(s))
        add_ac(inner,lift_B(merge_at_root(e,s),1-s.t));
    for (int kind : {0,1,2}) {
        Family ps, left, direct, via;
        for (const auto &p : f) if ((many(p) ? p.t : 2) == kind) {
            add_ac(ps,p);
            for (const auto &s : f) if (many(s)) add_ac(left,merge_at_root(p,s));
        }
        for (const auto &a : left) {
            auto z = lift_B(merge_at_root(a,u),1);
            z.t = 0; // The correction is for alpha, not for this bit.
            add_ac(direct,z);
        }
        for (const auto &p : ps) for (const auto &h : inner)
            add_ac(via,lift_B(merge_at_root(p,h),p.t));
        for (const auto &a : direct) for (const auto &b : via)
            add_ac(result,max_v(a,b,0));
        cout << "group " << kind << " direct " << direct.size()
             << " via " << via.size() << " total " << result.size() << '\n';
    }
    return result;
}

Family mandatory(const Family &f) {
    Family result, inner;
    for (const auto &q : f) if (many(q) && q.t)
        for (const auto &s : f) if (!s.t)
            add_ac(inner,lift_B(merge_at_root(q,s),0));
    for (const auto &p : f) if (many(p)) for (const auto &h : inner)
        add_ac(result,lift_B(merge_at_root(p,h),0));
    cout << "mandatory inner " << inner.size() << " result " << result.size() << '\n';
    return result;
}
} // namespace

int main() {
    positive_limit = 14;
    Family f;
    if (check_cactus_all(f)) return 1;
    auto a = when_optional(f);
    auto b = mandatory(f);
    return stems(f,a,b) ? 0 : 1;
}
