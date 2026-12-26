// One contact can be separated from the rest, while keeping q fixed.
// See PeelContact.md.
#define main tricyclic_contact_program
#include "check_tricyclic_contact.cpp"
#undef main

namespace {
// Select which inputs should use the second construction. All choices
// are verified together by stems(), independently of this search.
struct Trial {
    const Family &f;
    Family kept;

    bool accept(const Profile &x) {
        if (covers(f,x) || covers(kept,x)) return true;
        Family pending{x};
        for (size_t i = 0; i < pending.size(); ++i) {
            auto q = pending[i];
            if (!good(q) || i >= 256) return false;
            for (const auto &p : f) {
                auto z = merge_at_root(p,q);
                if (!covers(f,z) && !covers(kept,z) && !covers(pending,z))
                    pending.push_back(z);
            }
        }
        for (const auto &z : pending) add_ac(kept,z);
        return true;
    }
};

Profile final_cut(const Profile &h) {
    return lift_B(merge_at_root(leaf(),h),0);
}
} // namespace

int main() {
    positive_limit = 14;
    Family f;
    if (check_cactus_all(f)) return 1;
    Trial trial{f,{}};
    Family paid_branches, result;
    for (const auto &u : f) add_ac(paid_branches,paid(u));
    int groups = 0, refined = 0;
    size_t tested = 0;
    for (const auto &q : f) if (many(q) && q.t) {
        Family first, need;
        for (const auto &s : f) if (!s.t)
            add_ac(first,lift_B(merge_at_root(q,s),0));
        for (const auto &h : first) {
            auto z = final_cut(h);
            if (trial.accept(z)) add_ac(result,z);
            else need.push_back(h);
        }
        if (need.empty()) continue;
        ++groups;
        refined += need.size();
        Family second;
        for (const auto &h : first) for (const auto &u : paid_branches) {
            auto z = merge_at_root(h,u);
            z.t = 1;
            add_ac(second,z);
        }
        for (const auto &h : need) for (const auto &b : second) {
            ++tested;
            add_ac(result,final_cut(max_v(h,b,1)));
        }
    }
    cout << "groups " << groups << " refined " << refined << " pairs " << tested
         << " result " << result.size() << '\n';
    return stems(f,result,{}) ? 0 : 1;
}
