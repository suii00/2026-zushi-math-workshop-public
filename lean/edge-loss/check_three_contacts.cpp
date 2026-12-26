// Three contacts in a tree. See ThreeContacts.md.
#define main tricyclic_contact_program
#include "check_tricyclic_contact.cpp"
#undef main

namespace {
// The bit 1 charges t_y even if an earlier child had bit 1.
// Restore the interpretation of the bit at the end of the construction.
Profile attach(const Profile &x, const Profile &y) {
    assert(x.t == 1);
    auto z = merge_at_root(x,y);
    z.t = 1;
    return z;
}

Family append_one(const Family &a, const Family &b) {
    Family out;
    for (const auto &x : a) for (const auto &y : b) add_ac(out,attach(x,y));
    return out;
}

// L is the tree left after deleting the three leaves. Choose as root
// one of their neighbours. All three are mandatory in L.
Family choose_neighbour(const Family &trees) {
    const auto e = leaf();
    Family branches{e}, inner, roots;
    for (const auto &a : trees) for (const auto &b : trees) {
        auto z = merge_at_root(a,b);
        if (many(a)) {
            // A root of degree at least two.
            add_ac(branches,z);
            if (z.t) add_ac(roots,z);
        }
        // A leaf whose remaining tree has at least three vertices.
        if (many(a) || many(b)) add_ac(branches,merge_at_root(e,z));
    }
    for (const auto &a : trees) if (many(a)) {
        auto z = merge_at_root(e,a);
        if (!z.t) add_ac(inner,z);
        for (const auto &b : branches) {
            z = merge_at_root(a,b);
            if (!z.t) add_ac(inner,z);
        }
    }
    for (const auto &b : inner) add_ac(roots,merge_at_root(e,b));
    cout << "branches " << branches.size() << " inner " << inner.size()
         << " roots " << roots.size() << '\n';
    return roots;
}

Family three_leaves(const Family &trees, const Family &qs) {
    const auto e = leaf(), d = paid(e);
    auto roots = choose_neighbour(trees);
    Family out;
    for (const auto &l : roots) {
        auto a = merge_at_root(e,l);
        assert(!a.t);
        for (const auto &q : qs) {
            auto z = attach(attach(attach(q,a),d),d);
            z = max_v(z,attach(attach(attach(q,d),a),d),1);
            z = max_v(z,attach(attach(attach(q,d),d),a),1);
            add_ac(out,z);
        }
    }
    return out;
}

Family two_leaves(const Family &trees, const Family &qs, const Family &arms) {
    const auto e = leaf(), d = paid(e);
    Family left, mid;
    for (const auto &a : trees) if (a.t && many(a)) add_ac(left,merge_at_root(e,a));
    for (const auto &q : qs) for (const auto &t : left) {
        auto z = attach(attach(q,t),d);
        add_ac(mid,max_v(z,attach(attach(q,d),t),1));
    }
    return append_one(mid,arms);
}

bool tree_certificate(const Family &trees) {
    if (!covers(trees,leaf())) return false;
    for (const auto &a : trees) for (const auto &b : trees) {
        const auto z = merge_at_root(a,b);
        if (!many(z) || !covers(trees,z)) return false;
    }
    cout << "trees " << trees.size() << " pairs " << trees.size()*trees.size() << '\n';
    return true;
}
} // namespace

int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    auto trees = find_tree_family();
    if (!tree_certificate(trees)) return 1;
    Family qs, optional, arms, all;
    for (const auto &q : f) if (q.t) add_ac(qs,q);
    for (const auto &a : trees) {
        if (!a.t) add_ac(optional,a);
        add_ac(all,paid(a));
        if (many(a)) add_ac(arms,paid(a));
    }
    auto base = append_one(qs,optional);
    auto line = append_one(append_one(base,optional),all);
    auto fork = append_one(append_one(base,arms),arms);
    auto two = two_leaves(trees,qs,arms);
    auto three = three_leaves(trees,qs);
    cout << "line " << line.size() << " fork " << fork.size()
         << " two " << two.size() << " three " << three.size() << '\n';

    Family h, result;
    for (auto family : {&line,&fork,&two,&three})
        for (const auto &z : *family) add_ac(h,z);
    for (const auto &p : f) for (const auto &z : h)
        add_ac(result,lift_B(merge_at_root(p,z),0));
    cout << "inner " << h.size() << " result " << result.size() << '\n';
    return stems(f,result,{}) ? 0 : 1;
}
