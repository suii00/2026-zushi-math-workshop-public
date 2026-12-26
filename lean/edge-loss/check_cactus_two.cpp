// A cactus with two cycles, rooted at any vertex. See CactusTwo.md.
// Compile this file alone; first run the complete unicyclic certificate.
#define CHECK_CACTUS_TWO
#include "check_unicyclic_sharp.cpp"

namespace {
using Family = vector<Profile>;

bool one_vertex(const Profile &p) {
    return p.v[0] != missing;
}

int kind(const Profile &p) {
    return one_vertex(p) ? 2 : p.t;
}

bool nonnegative(const Profile &p) {
    for (int i = 0; i < W; ++i)
        if (p.v[2*i] >= fee[i]) return true;
    return false;
}

// Minima are taken with t fixed, except where the output t is assigned
// separately. The operation add_ac preserves coverage of every input.
bool on_cycle(const Family &trees, const Family &small) {
    Family drop;
    for (auto &p : trees) add_ac(drop, drop_full(p));
    size_t pairs = 0;
    for (int pos : {0, 2}) {
        const auto &at_root = pos == 0 ? small : trees;
        const auto &arc = pos == 2 ? small : trees;
        Family left;
        for (auto &p : at_root) for (auto &d : drop)
            add_ac(left, merge_at_root(p, d));
        for (auto &p : left) for (auto &r : arc) {
            if (!merge_at_root(p, r).good1_single()) return false;
            ++pairs;
        }
    }
    cout << "cycle_root pairs=" << pairs << endl;
    return true;
}

// First cut v1-v2 (A), second cut v0-v_last (B).
// pos: the unicyclic attachment is at v0, at v1, or on the residual arc.
// The two arc profiles may be chosen independently; the two t values
// are retained to compare the respective independence numbers.
size_t cycles(Family &base, const Family &trees, const Family &small, int pos) {
    const auto &x = pos == 0 ? small : trees;
    const auto &y = pos == 1 ? small : trees;
    const auto &arc = pos == 2 ? small : trees;
    Family root[3], drop[3], child[3][2];
    for (auto &p : x) root[kind(p)].push_back(p);
    for (auto &p : y) {
        add_ac(drop[kind(p)], drop_full(p));
        for (auto &q : arc) {
            if (pos == 2 && one_vertex(q)) continue;
            add_ac(child[kind(p)][q.t], merge_at_root(p, q));
        }
    }
    size_t pairs = 0;
    for (int a : {2, 1, 0}) for (int b : {2, 1, 0}) {
        if (a == 2 && b == 2) continue;   // handled by bare()
        if (pos == 1 && a != 2) continue; // orient towards pos=2 instead
        Family left, A[2], B[2];
        for (auto &p : root[a]) for (auto &d : drop[b])
            add_ac(left, merge_at_root(p, d));
        for (auto &p : left) for (auto &r : arc)
            add_ac(A[r.t], merge_at_root(p, r));
        for (auto &p : root[a]) for (int q : {0, 1}) for (auto &yq : child[b][q])
            add_ac(B[q], merge_at_root(p, yq));

        int x0 = a != 0, x1 = b != 0;
        for (int r : {0, 1}) for (int q : {0, 1}) for (int db : {0, 1}) {
            int bt = x0 * (1 - x1 * (1 - q));
            int tr = bt - db;
            int da = db + x1*q + x0*x1*(1-q) - x0*max(x1,r);
            if (tr < 0 || da < 0 || da > 1) continue;
            if ((tr && r) || (db && !r)) continue;
            for (auto &pa : A[r]) {
                auto sa = shift_v(pa, da);
                sa.t = tr;
                pairs += B[q].size();
                if (covers(base, sa)) continue;
                for (auto &pb : B[q]) {
                    assert(pb.t == bt);
                    add_ac(base, max_v(sa, lift_B(pb, db), tr));
                }
            }
        }
    }
    return pairs;
}

// Bare root and bare neighbours. For length >= 5 orient so that v2
// carries a tree. For q=1 also repair cut A by jumping via v3. For
// q=0 use the shared profile at v2 for cuts D (v2-v3) and B.
size_t bare(Family &base, const Family &trees, const Family &small) {
    const auto e = leaf();
    const auto left = merge_at_root(e, drop_full(e));
    const auto both = merge_at_root(e, e);
    Family rest, A[2], B;
    size_t pairs = 0;
    for (auto &z : small) if (!one_vertex(z)) {
        auto r = merge_at_root(e, z);
        auto pa = merge_at_root(left, r);
        // Length 4. The same z is used on both sides.
        auto tb4 = merge_at_root(e, merge_at_root(e, merge_at_root(z, e)));
        assert(!tb4.t);
        add_ac(base, max_v(pa, lift_B(tb4, 0), 0));
        ++pairs;

        // Length >= 5. Here z is the remaining arc in either orientation.
        add_ac(rest, r);
        auto adjusted = shift_v(merge_at_root(both, r), -2);
        add_ac(A[r.t], max_v(pa, adjusted, pa.t));
        if (z.t) add_ac(B, merge_at_root(e, merge_at_root(e, z)));
    }
    for (int r : {0, 1}) for (auto &pa : A[r]) for (auto &pb : B) {
        assert(pb.t == 1);
        // q=1 implies t=1-db. Thus db=r.
        add_ac(base, max_v(shift_v(pa, r), lift_B(pb, r), 1-r));
        ++pairs;
    }

    // q=0 forces db=0 and t=0. Use only the bound delta_D >= 0.
    for (auto &p : trees) {
        auto m = merge_at_root(e, merge_at_root(e, drop_full(p)));
        Family d, b;
        for (auto &r : rest) add_ac_v(d, merge_at_root(m, r));
        for (auto &z : small) if (!one_vertex(z)) {
            auto q = merge_at_root(p, z);
            if (q.t) continue;
            auto tb = merge_at_root(e, merge_at_root(e, q));
            add_ac(b, lift_B(tb, 0));
        }
        for (auto &pd : d) for (auto &pb : b) {
            add_ac(base, max_v(pd, pb, 0));
            ++pairs;
        }
    }
    return pairs;
}
} // namespace

int main() {
    Family trees, initial;
    if (check_unicyclic_sharp(trees, initial)) return 1;
    Family small;
    for (auto &p : initial) add_ac(small, p);
    for (auto &p : trees) add_ac(small, p);
    for (auto &p : initial) if (!covers(small, p)) return 1;
    for (auto &p : trees) if (!covers(small, p)) return 1;
    for (auto &p : small) if (one_vertex(p) && !weaker(leaf(), p)) return 1;
    if (!covers(small, leaf())) return 1;
    cout << "combined profiles=" << small.size() << endl;

    negative_limit = 25;
    if (!on_cycle(trees, small)) return 1;
    Family base;
    size_t bridges = 0;
    for (auto &p : small) if (!one_vertex(p))
        for (auto &q : small) if (!one_vertex(q)) {
            auto z = merge_at_root(p, q);
            if (!z.good1_single()) return 1;
            add_ac(base, z);
            ++bridges;
        }
    cout << "bridge pairs=" << bridges << endl;
    for (int pos : {0, 1, 2}) {
        auto pairs = cycles(base, trees, small, pos);
        cout << "position " << pos << " pairs=" << pairs << endl;
    }
    auto pairs = bare(base, trees, small);
    cout << "bare pairs=" << pairs << " base=" << base.size() << endl;

    auto closed = close_under_stems(base, trees);
    Family group[2];
    size_t zero = 0;
    for (auto &p : closed) {
        if (!nonnegative(p)) return 1;
        if (!p.good1_single()) ++zero;
        group[p.t].push_back(p);
    }
    for (auto &p : base) if (!covers(group[p.t], p)) return 1;
    size_t stems = 0;
    for (auto &p : trees) for (auto &q : closed) {
        auto z = merge_at_root(p, q);
        if (!one_vertex(p) && !z.good1_single()) return 1;
        if (!covers(group[z.t], z)) return 1;
        ++stems;
    }
    cout << "closed=" << closed.size() << " stem_pairs=" << stems
         << " zero_margin=" << zero << endl;
    return 0;
}
