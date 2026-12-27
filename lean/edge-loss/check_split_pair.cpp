// Two degree-two contacts whose deletion leaves two components.
// Generalization to two arbitrary cacti or theta graphs. See SplitPair.md.
#include "rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"
#include "stem_groups.hpp"
#include "entry_groups.hpp"
#include "crown_groups.hpp"
#include "pair_cuts.hpp"

namespace {
struct Proof : PairCuts {
    using PairCuts::PairCuts;

    // The v side, computed in either order. The final nominal bit is 1.
    Profile far(const Profile &x,const Profile &y) const {
        assert(x.t+y.t<=1);
        return branches(x,y);
    }

    // Only X has the same contact. Missing edges at q and u cannot
    // cause simultaneous collisions, since the edge qu was retained.
    Profile side(const Profile &u) const {
        return max_v(merge_at_root(drop_full(e),drop_full(u)),
                     shift_v(merge_at_root(e,u),-2),1);
    }

    // U_ from (D_,U_), (DD_,U_) with two common contacts, and from
    // (U_,U_) with one common contact and the other private side a point.
    static void extra_u(Profile &z,const Profile &x,const Profile &y,
                        const string &word,int gain) {
        int i=index_of(word),j=index_of("U_");
        if (x.v[i]==missing || y.v[j]==missing) return;
        int val=x.v[i]+y.v[j]+gain+5*(x.t+y.t);
        z.v[j]=max(z.v[j],val);
        z.v[j-1]=max(z.v[j-1],val);
        z.normalize();
    }

    // Both contacts common, or just the first, with U a single point.
    // The first argument can have either bit. The second has bit zero.
    void points(const Family &xs,const Family &ys,const Family &vs) {
        auto both_q=reserve(e),one_q=side(e);
        Family need_both,need_one;
        for (const auto &v:vs) {
            if (!at_root(combine(both_q,v))) add_ac(need_both,v);
            if (!at_root(combine(one_q,v))) add_ac(need_one,v);
        }
        size_t both_count=0,one_count=0;
        auto test=[&](const Profile &x,const Profile &y) {
            auto v=far(x,y);
            if (covers(need_both,v)) {
                auto z=combine(both_q,v);
                if (!at_root(z)) {
                    ++both_count;
                    for (const string &word:{string("D_"),string("DD_")}) {
                        extra_u(z,x,y,word,3);
                        extra_u(z,y,x,word,3);
                    }
                    assert(at_root(z));
                }
            }
            if (covers(need_one,v)) {
                auto z=combine(one_q,v);
                if (!at_root(z)) {
                    ++one_count;
                    extra_u(z,x,y,"U_",4);
                    assert(at_root(z));
                }
            }
        };
        // A one-contact correction uses U_ on each input. Thus swapping
        // the inputs changes no numerical bound when both bits are zero.
        for (size_t i=0;i<xs.size();++i)
            for (size_t j=(&xs==&ys?i:0);j<ys.size();++j) test(xs[i],ys[j]);
        cout<<"extra U "<<both_count<<' '<<one_count<<endl;
    }

    // The unshared component is a cactus; its q-side is not a point.
    // Try a second cut only on the remaining projections, using the
    // very same X and allowing any second rooting of that cactus.
    void cactus_side(const Family &xs) {
        auto as=bits(f,0);
        auto vs=products(xs,as,[&](const auto &x,const auto &a){return far(x,a);});
        Family weak_u,weak_v;
        for (const auto &u:f) if (large(u)) {
            auto q=side(u);
            for (const auto &v:vs) if (!at_root(combine(q,v))) {
                add_ac(weak_u,u);
                add_ac(weak_v,v);
            }
        }
        size_t count=0;
        if (!weak_v.empty()) for (const auto &x:xs) for (const auto &a:as) {
            auto v=far(x,a);
            if (!covers(weak_v,v)) continue;
            for (const auto &u:weak_u) {
                auto z=combine(side(u),v);
                if (at_root(z)) continue;
                assert(!u.t);
                ++count;
                for (const auto &y:as) {
                    auto second=combine(reserve(e),far(x,y));
                    assert(at_root(max_v(z,second,0)));
                }
            }
        }
        cout<<"shared X "<<weak_u.size()<<' '<<weak_v.size()<<" cases "<<count<<endl;
    }

    // Neither contact is common. At most one origin can have more than
    // one omitted edge. Two jumps in total suffice. Keep the less costly
    // estimate when one end is known empty.
    Family branches_q(const Family &us,const Family &ws) {
        return products(us,ws,[&](const auto &u,const auto &w){
            auto a=branches(drop_full(u),drop_full(w));
            auto b=shift_v(branches(u,w),-2);
            return max_v(max_v(a,b,1),branches(reserve(u),reserve(w)),1);
        });
    }
    void require_both(const Family &qs,const Family &vs,const string &name) {
        auto out=products(qs,vs,[&](const auto &q,const auto &v){return combine(q,v);});
        require_roots(out,name);
    }

    Family far_rows(const Family &xs,const Family &ys) const {
        Family out;
        for (size_t i=0;i<xs.size();++i)
            for (size_t j=(&xs==&ys?i:0);j<ys.size();++j) add_ac(out,far(xs[i],ys[j]));
        return out;
    }

    void run() {
        auto zero=bits(both,0),one=bits(both,1);
        add_ac(one,e);
        auto arms=apply_rows(large_rows(trees),[&](const auto &u){return side(u);});
        auto a=far_rows(zero,zero),b=far_rows(one,zero);
        cout<<"far rows "<<a.size()<<' '<<b.size()<<endl;
        points(zero,zero,a);
        points(one,zero,b);
        require_both(arms,a,"one common optional");
        require_both(arms,b,"one common mandatory");
        cactus_side(zero);
        cactus_side(one);

        require_both(branches_q(f,f),a,"different contacts");
        auto split=far_rows(bits(trees,0),zero);
        require_both(branches_q(d,trees),split,"opposite branches");
        cout<<"pass "<<frozen<<" roots "<<roots.size()<<" extra "<<extra.size()<<endl;
    }
};
} // namespace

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
