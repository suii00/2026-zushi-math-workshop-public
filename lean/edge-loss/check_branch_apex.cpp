// A root with an exceptional component. See BranchApex.md.
#define main cactus_stems_main
#include "check_cactus_stems.cpp"
#undef main

namespace {
Profile reserve_q(const Profile &q) {
    return max_v(drop_full(q),shift_v(q,-2),q.t);
}

// H has just one contact. The only OTHER component C is a cactus,
// with several contacts. Its representative is recomputed at a cut.
// Throughout this class the original root is mandatory.
struct SecondComponent {
    const Family &f;
    const Profile &h;
    Profile e = leaf();
    size_t cuts = 0, revisit = 0;

    // A lower bound for C rooted at one contact.
    bool use(const Profile &c) const {
        if (c.t) return false;
        auto p = merge_at_root(e,c);
        return good(lift_B(merge_at_root(p,h),0)) ||
               good(merge_at_root(lift_B(p,0),h));
    }

    // Remove the part Q containing only one contact q, keep a second
    // contact in S. Restore q-S at the end of the join with Q.
    bool cut(const Profile &s, const Profile &q) const {
        auto p = merge_at_root(e,s);
        auto r = lift_B(p,0);
        auto j = reserve_q(q);
        return good(merge_at_root(merge_at_root(r,j),h)) ||
               good(merge_at_root(merge_at_root(r,h),j)) ||
               good(merge_at_root(lift_B(merge_at_root(p,h),0),j));
    }

    bool check(const Family &trees) {
        // If the cut is on a cycle and C has rank at most two,
        // at least one part must be a tree.
        for (const auto &s : f) if (!s.t) for (const auto &q : trees) {
            ++cuts;
            if (!cut(s,q)) return false;
        }
        for (const auto &s : trees) if (!s.t) for (const auto &q : f) {
            ++cuts;
            if (!cut(s,q)) return false;
        }
        // Otherwise q is attached to S by just one bridge.
        for (const auto &q : f) for (const auto &s : f) if (!s.t) {
            ++cuts;
            if (!cut(s,q)) {
                for (const auto &v : f) {
                    auto w = merge_at_root(q,v);
                    ++revisit;
                    if (!w.t && !use(w)) return false;
                }
                break;
            }
        }
        cout << "second cuts " << cuts << " bridge pairs " << revisit << '\n';
        return true;
    }
};

bool check_special(const Family &f, const Family &trees, const Family &base) {
    Family z;
    for (const auto &t : trees) for (const auto &b : base)
        add_ac(z,merge_at_root(t,b));
    size_t direct = 0, weak = 0, single = 0, cuts = 0;
    cout << "trees " << trees.size() << " base " << base.size()
         << " contacts " << z.size() << endl;
    for (const auto &p : f) {
        bool again = false;
        for (const auto &h : z) {
            auto g = merge_at_root(p,h);
            ++direct;
            if (!good(lift_B(g,g.t))) return false; // root not mandatory
            if (!g.t || good(lift_B(g,0))) continue;
            ++weak;
            again = true;
            // No omitted edges other than those reaching H.
            if (!good(g)) return false;
            if (!nonsingleton(p)) continue;
            // H has one contact, another component V has several.
            bool need_cut = false;
            for (const auto &u : f) if (u.t) for (const auto &v : f) if (!v.t) {
                auto r = merge_at_root(u,v);
                if (!weaker(p,r) || good(lift_B(merge_at_root(r,h),0))) continue;
                if (nonsingleton(u)) return false;
                ++single;
                need_cut = true;
            }
            if (need_cut && !SecondComponent{f,h}.check(trees)) return false;
        }
        if (!again) continue;
        // H has another contact. The table for S is unrelated to h.
        Family possible;
        for (const auto &s : z) if (!s.t)
            add_ac(possible,lift_B(merge_at_root(p,s),0));
        for (const auto &q : trees) {
            auto j = reserve_q(q);
            for (const auto &r : possible) {
                ++cuts;
                if (!good(merge_at_root(r,j))) return false;
            }
        }
    }
    cout << "direct " << direct << " reconsider " << weak
         << " single " << single << " multiple " << cuts << '\n';
    return true;
}
} // namespace

int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    sort(f.begin(),f.end(),[](const auto &a,const auto &b) {
        return tie(a.t,a.v) < tie(b.t,b.v);
    });
    Certificate c(f);
    if (!c.start() || !c.close() || !c.verify()) return 1;
    auto trees = find_tree_family();
    if (!covers(trees,leaf())) return 1;
    for (const auto &u : trees) for (const auto &v : trees)
        if (!covers(trees,merge_at_root(u,v))) return 1;
    Family base;
    for (const auto &p : f) if (nonsingleton(p)) add_ac(base,p);
    for (const auto &p : c.extra) add_ac(base,p);
    return check_special(f,trees,base) ? 0 : 1;
}
