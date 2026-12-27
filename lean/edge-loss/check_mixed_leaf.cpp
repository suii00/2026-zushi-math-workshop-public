// One leaf and one vertex of degree two in the remaining rank-three case.
// See MixedLeaf.md. The filters are rechecked with both closures fixed.
#include "rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"
#include "stem_groups.hpp"
#include "entry_groups.hpp"
#include "crown_groups.hpp"
#include "root_patch.hpp"

namespace {
struct Mixed : CrownGroups {
    using CrownGroups::CrownGroups;

    // q has parent y. The other part V includes the mandatory vertex v.
    Profile cut(const Profile &y,const Profile &v) const {
        assert(v.t);
        auto combine=[&](const Profile &paid) {
            auto arm=merge_at_root(e,paid);
            auto a=merge_at_root(merge_at_root(e,v),arm);
            auto b=merge_at_root(merge_at_root(e,arm),v);
            assert(!a.t && !b.t);
            return max_v(a,b,0);
        };
        return max_v(combine(lift_B(y,y.t)),drop_full(combine(one_step(y))),0);
    }

    // v has two neighbours u,w in a single component T of V-v. Split
    // T at u. All missing edges lead from u to the part containing w.
    Profile split(const Profile &u,const Profile &a) const {
        assert(!a.t);
        auto left=merge_at_root(e,reserve(u));
        auto right=merge_at_root(e,a);
        left.t=right.t=1;
        return max_v(merge_at_root(left,a),merge_at_root(right,reserve(u)),1);
    }

    // Two projections suffice because the next test permits every pairing.
    struct Need { Family ys,vs; };
    Need missing_pairs(const Family &ys,const Family &vs) {
        Need out;
        for (const auto &y:ys) for (const auto &v:vs) if (!at_root(cut(y,v))) {
            add_ac(out.ys,y);
            add_ac(out.vs,v);
        }
        return out;
    }
    Need improve(const Need &need,const Family &more) {
        Need out;
        assert(!more.empty());
        for (const auto &x:more) for (const auto &y:need.ys) {
            assert(x.t);
            if (at_root(cut(y,x))) continue;
            for (const auto &v:need.vs) {
                auto w=max_v(x,v,1);
                if (!at_root(cut(y,w))) {
                    add_ac(out.ys,y);
                    add_ac(out.vs,w);
                }
            }
        }
        return out;
    }
    void require_more(const Need &need,const Family &more,const string &label) {
        auto z=improve(need,more);
        assert(z.ys.empty() && z.vs.empty());
        cout<<label<<" rows "<<more.size()<<endl;
    }

    void theta_side() {
        auto need=missing_pairs(d,types(f,1));
        auto half=join({e},bits(trees,0));
        require_more(need,join(half,bits(trees,0)),"two trees");
        auto pairs=products(trees,bits(trees,0),[&](const auto &u,const auto &a) {
            return split(u,a);
        });
        require_more(need,pairs,"one tree");
        // y is a neighbour of v. Keep both edges to y on the local board
        // p,q,v and reserve the other edge from v. Share the table of Y.
        RootPatch shared(3,0,{{0,1},{0,2}},{1,2},2);
        auto weak=improve(need,half);
        for (const auto &y:weak.ys) for (const auto &v:weak.vs) {
            auto old=cut(y,v);
            if (at_root(old)) continue;
            for (const auto &s:trees) if (large(s)) {
                auto r=merge_at_root(y,s);
                assert(at_root(max_v(old,shared.use(r,2-r.t,0),0)));
            }
        }
        cout<<"shared "<<weak.ys.size()<<' '<<weak.vs.size()<<endl;
    }

    void many_edges() {
        auto need=missing_pairs({e},bits(both,1));
        auto half=join({e},bits(both,0));
        require_more(need,half,"one neighbour");
        // One part has rank at most one. Add it last.
        require_more(need,join(half,bits(f,0)),"two parts");
        auto pairs=apply_rows(bits(f,0),[&](const auto &u) {
            return lift_B(merge_at_root(e,u),0);
        });
        require_more(need,pairs,"connected");
    }

    // T has leaves u,w, at the mandatory vertices a,b of Z=T-u-w.
    void leaves(const Need &old) {
        RootPatch patch(3,0,{{0,1},{0,2}},{1},2);
        auto from_z=[&](const Profile &z) {
            assert(z.t);
            auto at_w=split(e,merge_at_root(e,z));
            return max_v(at_w,patch.use(z,1,1),1);
        };
        auto weak=improve(old,apply_rows(bits(d,1),from_z));
        cout<<"leaf neighbours "<<weak.vs.size()<<endl;
        // The mandatory vertex a is on the theta core, or it has a
        // nontrivial tree on its side of the bridge towards that core.
        auto core=products(types(f,1),apply_rows(trees,reserve),
            [](const auto &r,const auto &q) {
                auto h=merge_at_root(r,q);
                h.t=1;
                return h;
            });
        auto branch=join(types(trees,1),bits(d,0));
        require_more(old,apply_rows(core,from_z),"mandatory core");
        require_more(old,apply_rows(branch,from_z),"mandatory branch");

        // Both a,b are leaves of Z. Keep the edge at a and omit that at b.
        RootPatch path(5,0,{{0,1},{1,2},{0,3},{3,4}},{2},4);
        auto more=apply_rows(bits(d,0),[&](const auto &x) {return path.use(x,3,1);});
        require_more(weak,more,"two longer arms");
    }

    void one_edge() {
        auto old=missing_pairs({e},bits(l,1));
        auto test=[&](const Family &us,const Family &as,const string &label) {
            auto v=products(us,bits(as,0),[&](const auto &u,const auto &a) {
                return split(u,a);
            });
            require_more(old,v,label);
        };
        test(large_rows(trees),both,"split tree");
        test({e},f,"split point");
        test(bits(d,1),trees,"split mandatory theta");

        // U is a theta with optional root. Compute both cuts using the
        // same U. The two rootings of the tree A may vary independently.
        size_t count=0;
        for (const auto &u:d) if (!u.t) {
            auto more=apply_rows(bits(trees,0),[&](const auto &a) {return split(u,a);});
            auto weak=improve(old,more);
            if (weak.vs.empty()) continue;
            ++count;
            for (const auto &a:trees) if (large(a)) {
                auto t=merge_at_root(u,a);
                assert(!t.t);
                auto v=lift_B(merge_at_root(e,t),0);
                for (const auto &x:weak.vs) assert(at_root(cut(e,max_v(v,x,1))));
            }
        }
        cout<<"shared optional theta "<<count<<endl;
        leaves(old);
    }

    void run() {
        auto basic=products(large_rows(trees),bits(l,1),
                            [&](const auto &y,const auto &v){return cut(y,v);});
        require_roots(basic,"private tree");
        theta_side();
        many_edges();
        one_edge();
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
    Mixed proof(g);
    proof.run();
    proof.freeze_roots();
    proof.run();
}
