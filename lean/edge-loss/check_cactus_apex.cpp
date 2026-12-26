// An apex over a cactus forest, with the root at the apex or across a bridge.
// See CactusApex.md. Run the cactus certificate, including rule generation.
#define CHECK_CACTUS_LOCAL
#include "check_cactus_all.cpp"

namespace {
bool proper(const Profile &p) { return p.v[0] == missing; }

Family one_contact(const Family &f, bool allow_singleton) {
    Family out;
    for (const auto &h : f) if (allow_singleton || proper(h))
        for (int d = 0; d <= 1-h.t; ++d)
            add_ac(out,lift_B(merge_at_root(leaf(),h),d));
    return out;
}

bool at_apex(const Family &f, const Family &many) {
    for (const auto &z : many) if (!good(z) || (!z.t && !z.good1())) return false;
    auto inner = one_contact(f,true);
    size_t total = 0, weak = 0;
    for (int a : {0,1}) for (int h = 0; h <= a; ++h) for (int r : {0,1}) {
        Family first, second;
        for (const auto &v : inner) if (v.t == r)
            for (const auto &q : f) if (q.t == a)
                add_ac(first,shift_v(merge_at_root(v,drop_full(q)),a*(1-h)*(1-r)));
        for (const auto &x : f) if (proper(x) && x.t == h)
            add_ac(second,lift_B(merge_at_root(leaf(),x),(1-r)*(1-h)));
        for (const auto &v : first) for (const auto &w : second) {
            auto z = max_v(v,w,r*(1-h));
            if (!good(z) || (!z.t && !z.good1())) return false;
            ++total;
            if (!z.good1()) ++weak;
        }
    }
    cout << "connected inner " << inner.size() << " pairs " << total
         << " non_strict " << weak << '\n';
    return true;
}

// Does keeping just pq fail to certify the bound at the new leaf x?
bool exceptional(const Profile &h) {
    auto e = leaf();
    return !good(merge_at_root(e,lift_B(merge_at_root(e,h),0)));
}

bool at_leaf(const Family &f) {
    auto e = leaf();
    size_t failures = 0, bridges = 0, cycles = 0, far = 0;
    Family dropped, left;
    for (const auto &p : f) {
        add_ac(dropped,drop_full(p));
        if (proper(p)) for (int d = 0; d <= 1-p.t; ++d) {
            auto z = lift_B(merge_at_root(e,p),d);
            if (!good(merge_at_root(e,z))) {
                if (p.t != 1) return false;
                ++failures;
            }
        }
        // Two leaves q and q' at a common vertex.
        if (exceptional(merge_at_root(e,merge_at_root(p,e)))) return false;
    }
    for (const auto &p : f) if (p.t) {
        if (proper(p)) for (const auto &q : f) if (!q.t) {
            if (exceptional(merge_at_root(p,q))) return false;
            ++bridges;
        }
        for (const auto &q : dropped) add_ac(left,merge_at_root(p,q));
    }
    for (const auto &p : left) for (const auto &q : f) if (!q.t) {
        auto z = merge_at_root(p,q);
        z.t = 1; // True bit of the intact cactus. Ignore any gain in alpha.
        if (exceptional(z)) return false;
        ++cycles;
    }
    Family branches;
    for (const auto &y : f)
        add_ac(branches,merge_at_root(e,lift_B(y,y.t)));
    auto inner = one_contact(f,false);
    for (const auto &v : inner) for (const auto &q : branches) {
        if (!good(merge_at_root(e,merge_at_root(v,q)))) return false;
        ++far;
    }
    cout << "leaf exceptions " << failures << " bridges " << bridges
         << " cycles " << cycles << " far " << far << '\n';
    return true;
}
} // namespace

int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    Family many;
    size_t raw = 0;
    for (const auto &d : f) if (proper(d)) for (const auto &h : f) if (proper(h)) {
        auto v = merge_at_root(d,h);
        for (int delta = 0; delta <= v.t; ++delta) {
            add_ac(many,lift_B(v,delta));
            ++raw;
        }
    }
    cout << "disconnected " << raw << " minimal " << many.size() << '\n';
    if (!at_apex(f,many) || !at_leaf(f)) return 1;
    auto single = one_contact(f,false);
    size_t across = 0;
    for (const auto &p : f) {
        for (const auto &q : many) {
            if (!good(merge_at_root(p,q))) return 1;
            ++across;
        }
        if (proper(p)) for (const auto &q : single) {
            if (!good(merge_at_root(p,q))) return 1;
            ++across;
        }
    }
    cout << "across_bridge " << across << '\n';
}
