// Two mandatory leaves whose neighbours are distinct. See LeafParents.md.
#include "rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"
#include "stem_groups.hpp"
#include "entry_groups.hpp"
#include "crown_groups.hpp"
#include "root_patch.hpp"

namespace {
struct Parents : CrownGroups {
    using CrownGroups::CrownGroups;

    // q is a leaf of H at y. Keep pv and pq. In the other component v
    // is a mandatory leaf. Its rooted table is the second argument.
    Profile cut(const Profile &y,const Profile &v) const {
        assert(v.t);
        auto combine=[&](const Profile &paid) {
            auto arm=merge_at_root(e,paid);
            auto a=merge_at_root(merge_at_root(e,v),arm);
            auto b=merge_at_root(merge_at_root(e,arm),v);
            assert(!a.t && !b.t);
            return max_v(a,b,0);
        };
        auto full=combine(lift_B(y,y.t));
        auto empty=drop_full(combine(one_step(y)));
        return max_v(full,empty,0);
    }
    Profile bare(const Profile &r) const {
        assert(!r.t);
        return cut(e,merge_at_root(e,r));
    }
    // First discard every y for which all possible opposite tables pass.
    Family need_side(const Family &ys,const Family &vs) {
        Family out;
        for (const auto &y:ys) {
            for (const auto &v:vs) if (!at_root(cut(y,v))) {
                out.push_back(y);
                break;
            }
        }
        return out;
    }

    void basic() {
        auto large_trees=large_rows(trees);
        auto other=join({e},bits(l,0));
        auto plain=products(large_trees,other,[&](const auto &y,const auto &v){
            return cut(y,v);
        });
        require_roots(plain,"private tree");
        require_roots(apply_rows(bits(both,0),[&](const auto &u){return bare(u);}),
                      "noncut degree at least two");

        // The two parents are leaves of R. Retain the last edge from z
        // into the remainder and reserve the missing edge from y.
        RootPatch ends(5,0,{{0,1},{1,2},{0,3},{3,4}},{4},2);
        require_roots(apply_rows(l,[&](const auto &u){return ends.use(u,2,0);}),
                      "two leaves of R");
    }

    // One parent z is a leaf in R. For the y side of rank one or two,
    // strengthen the table of R-z at y before adding q and v.
    void split_low(const Family &weak,int rank,int count) {
        int rem=4-rank-count;
        auto &ys=rank==1?f:both;
        auto &ds=rem==0?trees:rem==1?f:both;
        Family more;
        for (const auto &y:ys) if (large(y))
            for (const auto &u:ds) if (count==1 || large(u)) {
                auto a=merge_at_root(y,u);
                if (count==1) {
                    if (!a.t) add_ac(more,a);
                } else add_ac(more,lift_B(a,a.t));
            }
        assert(!more.empty());
        for (const auto &a:more) for (const auto &z:weak)
            assert(at_root(bare(max_v(z,a,0))));
        cout<<"split "<<rank<<' '<<count<<" rows "<<more.size()<<endl;
    }

    void split_high(const Family &weak) {
        // D has just one vertex. A six-cycle is attached at y.
        RootPatch cycle(5,0,{{0,1},{0,2},{2,3},{3,4}},{1,4});
        auto six=apply_rows(l,[&](const auto &y){return cycle.use(y,3-y.t,0);});
        require_roots(six,"six-cycle");

        // D has at least two vertices. Share Y across the two cuts.
        auto vs=join({e},join({e},types(trees,1)));
        auto needed=need_side(l,vs);
        for (const auto &y:needed) {
            Family a,b;
            for (const auto &v:vs) {
                auto h=cut(y,v);
                if (!at_root(h)) add_ac(a,h);
            }
            for (const auto &u:trees) if (large(u)) {
                auto h=merge_at_root(y,u);
                if (!h.t) for (const auto &z:weak) {
                    auto other=bare(max_v(z,h,0));
                    if (!at_root(other)) add_ac(b,other);
                }
            }
            for (const auto &u:a) for (const auto &v:b)
                assert(at_root(max_v(u,v,0)));
        }
        cout<<"shared rank three "<<needed.size()<<endl;
    }
    void one_leaf() {
        Family weak;
        for (const auto &z:l) if (!z.t && !at_root(bare(z))) weak.push_back(z);
        cout<<"bare rank three "<<weak.size()<<endl;
        for (int rank:{1,2}) for (int count=1;count<=4-rank;++count)
            split_low(weak,rank,count);
        split_high(weak);
    }

    // U(p,v), (r,z,v), (q,y,r), (r,z,*) produces U_ from D and DL_.
    static Profile middle(Profile base,const Profile &y,const Profile &z) {
        const int a=index_of("D"),b=index_of("DL_"),k=index_of("U_");
        if (y.v[a]!=missing && z.v[b]!=missing) {
            int value=y.v[a]+z.v[b]+9-5*(3-y.t-z.t);
            base.v[k]=max(base.v[k],value);
            base.v[k-1]=max(base.v[k-1],value);
            base.normalize();
        }
        return base;
    }
    Family extended_side(const Profile &y,const Profile &z) {
        Family out;
        for (const auto &u:trees) if (large(u)) {
            auto h=merge_at_root(z,u);
            if (!h.t) {
                auto w=cut(y,merge_at_root(e,h));
                if (!at_root(w)) add_ac(out,w);
            }
        }
        return out;
    }
    void both_cut() {
        auto ys=need_side(large_rows(f),join({e},bits(both,0)));
        auto zs=need_side(d,join({e},bits(f,0)));
        size_t single=0;
        for (const auto &y:ys) for (const auto &z:zs) {
            auto combine=[&](const auto &a,const auto &b) {
                assert(!a.t && !b.t);
                return max_v(cut(y,merge_at_root(e,b)),cut(z,merge_at_root(e,a)),0);
            };
            if (!y.t && !z.t) assert(at_root(combine(y,z)));
            auto direct=combine(merge_at_root(y,e),merge_at_root(z,e));
            if (!at_root(direct)) {
                ++single;
                assert(at_root(middle(direct,y,z)));
            }
            auto left=extended_side(y,z),right=extended_side(z,y);
            for (const auto &a:left) for (const auto &b:right)
                assert(at_root(max_v(a,b,0)));
        }
        cout<<"both cut "<<ys.size()<<' '<<zs.size()<<" middle "<<single<<endl;
    }
    void run() {
        basic();
        one_leaf();
        both_cut();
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
    Parents proof(g);
    proof.run();
    proof.freeze_roots();
    proof.run();
}
