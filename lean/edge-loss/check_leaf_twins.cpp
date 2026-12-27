// A square at a vertex of a graph of cycle rank three, with a stem from
// the opposite corner. See LeafTwins.md.
#include "rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"
#include "stem_groups.hpp"
#include "entry_groups.hpp"
#include "crown_groups.hpp"
#include "root_patch.hpp"

namespace {
struct Proof : CrownGroups {
    using CrownGroups::CrownGroups;
    // Label the square p,q,v,y by 0,1,2,3. In the last patch u is 4.
    RootPatch three{3,0,{{0,1},{0,2}},{1,2}};
    RootPatch four{4,0,{{0,1},{0,2},{1,3},{2,3}},{3},3};
    RootPatch five{5,0,{{0,1},{0,2},{1,3},{2,3},{3,4}},{4},3};

    Profile square(const Profile &r) const {
        return three.use(r,2-r.t,0);
    }

    // Keep one edge into S and reserve every other edge at y. For the
    // square calculation y is forbidden in the independence number.
    void split(const Family &as,const Family &ss,const string &label) {
        auto more=products(large_rows(as),ss,[](const auto &a,const auto &s) {
            auto v=merge_at_root(a,s);
            return lift_B(v,v.t);
        });
        auto rows=apply_rows(more,[&](const auto &r){return square(r);});
        require_roots(rows,label);
    }

    // Retain yu and omit the other edges from y into S. The same input
    // can be used directly or via the table at y.
    void verify(const Profile &s,const Profile *rest=nullptr) {
        auto direct=four.use(s,2,0);
        if (rest) {
            assert(s.t && !rest->t);
            direct=max_v(direct,five.use(*rest,3,0),0);
        }
        if (at_root(direct)) return;
        auto v=merge_at_root(e,s);
        auto a=lift_B(v,v.t);
        assert(at_root(max_v(direct,square(a),0)));
    }

    void exceptional() {
        for (const auto &s:f) if (large(s)) verify(s);
        for (const auto &s:d) if (!s.t) verify(s);

        // A mandatory u on the theta core: remove the branch of one
        // suitable neighbouring vertex, as in TwoTheta.md, section 3.
        auto parts=types(f,1),arms=apply_rows(trees,reserve);
        auto core=products(parts,arms,[](const auto &r,const auto &q) {
            auto h=merge_at_root(r,q);
            h.t=1;
            return h;
        });
        for (const auto &z:core) verify(z);

        // Off the core, decompose at the first bridge toward the core.
        auto opt=bits(d,0);
        auto many=join(types(trees,1),opt);
        for (const auto &z:many) verify(z);
        for (const auto &a:opt) verify(merge_at_root(e,a),&a);
        cout<<"theta core "<<core.size()<<" tree "<<many.size()
            <<" leaf "<<opt.size()<<endl;
    }

    void run() {
        auto bridge=apply_rows(join(trees,l),[&](const auto &r){return square(r);});
        require_roots(bridge,"one bridge");
        split(f,both,"cactus side");
        split(d,large_rows(f),"cactus branch");
        exceptional();
        cout<<"pass "<<frozen<<" roots "<<roots.size()<<" extra "<<extra.size()<<endl;
    }
};
}

int main(int argc,char **argv) {
    assert(argc==3);
    build_rules();
    ifstream a(argv[1]),b(argv[2]);
    ContactGraphs g;
    g.read(a,b);
    positive_limit=12;
    Proof proof(g);
    proof.run();
    proof.freeze_roots();
    proof.run();
}
