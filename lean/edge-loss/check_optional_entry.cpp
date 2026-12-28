// Proof for all optional entrances with at least one optional contact,
// and reductions when both contacts are mandatory. See OptionalEntry.md.
#include "rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"
#include "stem_groups.hpp"
#include "entry_groups.hpp"

namespace {
struct Optional : EntryGroups {
    Family parents[3],initial[3][2];
    using EntryGroups::EntryGroups;

    void start() {
        for (int i:{0,1,2}) {
            parents[i]=types(trees,i);
            for (int h:{0,1}) {
                auto rows=from_h(parents[i],bits(l,h));
                initial[i][h]=unresolved(rows);
                cout<<"initial "<<i<<" "<<h<<" need "<<initial[i][h].size()<<endl;
                if (i==1) assert(initial[i][h].empty());
            }
        }
    }

    // An optional contact q. Both Q and S have known rank ranges.
    void avoid(int mode,int i,int j) {
        const auto &ps=parents[i];
        const Family &right=mode==0?l:mode==1?both:mode==2?f:trees;
        const Family &side=mode==0?trees:mode==1?f:mode==4?l:d;
        auto qs=types(side,j);
        auto ss=large_rows(right);
        auto need=initial[i][0];
        if (need.empty()) return;
        if (i!=2 || j!=2
#ifdef CHECK_RANK29_CACTUS
            || mode==0 // Also resolve an optional leaf via its mandatory parent.
#endif
        ) {
            auto inner=products(qs,ss,[&](const auto &q,const auto &s){
                auto z=merge_at_root(q,s);
                return mode==1 || mode==3?lift_B(z,z.t):z;
            });
            need=combine(need,from_h(ps,bits(inner,0)));
        }
        if (need.empty()) return;
        auto left=join(ps,i==0?ss:bits(ss,1));
        auto arms=apply_rows(qs,reserve);
        auto bounds=products(left,arms,[](const auto &r,const auto &q){
            assert(!r.t);
            return shift_v(merge_at_root(r,q),q.t);
        });
        auto bad=combine(need,bounds);
        cout<<"avoid "<<mode<<" "<<i<<" "<<j<<" need "<<need.size()
            <<" unresolved "<<bad.size()<<endl;
        assert(bad.empty());
    }

    void triangle(int i) {
        auto rows=products(parents[i],l,[&](const auto &p,const auto &q){
            auto z=lift_B(merge_at_root(p,merge_at_root(q,e)),p.t);
            return max_v(cycle(p,q),z,0);
        });
        require_all(rows,"triangle "+to_string(i));
    }

    // q is mandatory and its side Q is not a singleton. The two neighbors
    // in the theta graph admit a simultaneous omission.
    void peel(int i) {
        auto base=join(types(trees,1),bits(both,0));
        auto sides=products(base,apply_rows(trees,reserve),[](const auto &a,const auto &b){
            auto z=merge_at_root(a,b);
            z.t=1;
            return z;
        });
        require_all(from_h(parents[i],sides),"peel "+to_string(i));
    }

    // Q is an arbitrary nontrivial tree with one edge into S. Use the
    // same Q row in the cuts at q and at the opposite contact v.
    void opposite(const Family &need,const Family &qs) {
        int more=0;
        auto low=bits(l,0);
        for (const auto &q:qs) {
            auto via=from_h({e},join({q},low));
            auto gap=combine(need,via);
            if (gap.empty()) continue;
            auto by_v=[&](int bit) {
                auto cut=apply_rows(bits(l,bit),[&](const auto &s){
                    auto left=merge_at_root(merge_at_root(e,s),reserve(q));
                    auto right=merge_at_root(merge_at_root(e,reserve(q)),s);
                    return max_v(left,right,0);
                });
                return combine(gap,cut);
            };
            assert(by_v(0).empty());
            auto last=by_v(1);
            if (last.empty()) continue;
            ++more;
            for (int rank:{1,2,3}) {
                const Family &opposite_side=rank<2?f:rank==2?d:l;
                const Family &middle=rank<3?l:trees;
                auto s=join({q},bits(middle,0));
                auto arms=apply_rows(bits(opposite_side,1),reserve);
                assert(combine(last,join(join({e},s),arms)).empty());
            }
        }
        cout<<"opposite repeated Q "<<more<<endl;
    }

    // q is mandatory and has one edge into S.
    void require_bridge(int mode,int i) {
        const Family &ps=parents[i];
        auto need=initial[i][1];
        auto qs=mode==0?types(trees,1):mode==1?types(f,1):bits(d,1);
        const Family &ss=mode==0?l:mode==1?both:f;
        auto via=from_h(ps,join(qs,bits(ss,0)));
        need=combine(need,via);
        if (!need.empty()) {
            auto bounds=join(join(ps,large_rows(ss)),apply_rows(qs,reserve));
            need=combine(need,bounds);
        }
        cout<<"require bridge "<<mode<<" "<<i<<" repeated input "<<need.size()<<endl;
        if (need.empty()) return;
        assert(mode==0 && i==2);
        opposite(need,qs);
    }

    // Q carries rank three. The opposite v is a leaf of the attached tree.
    void high_three(int i) {
        auto qs=bits(l,1);
        const auto &ps=parents[i];
        auto via=from_h(ps,join(qs,bits(trees,0)));
        auto need=combine(initial[i][1],via);
        if (need.empty()) return;
        auto other=join(qs,trees);
        for (int j:{0,1}) {
            auto direct=join(join(ps,bits(trees,j)),apply_rows(qs,reserve));
            auto reverse=join(join(ps,bits(other,j)),{reserve(e)});
            auto left=combine(combine(need,direct),reverse);
            cout<<"rank three "<<i<<" "<<j<<" unresolved "<<left.size()<<endl;
            assert(left.empty());
        }
    }

    // Q is a theta with two additional edges into a tree. If v is not
    // on the path between the contacts, cut beyond the mandatory leaf.
    void high_two(int i) {
        const auto &ps=parents[i];
        auto qs=bits(d,1);
        auto middle=join(join(qs,trees),trees);
        auto path=join(join(ps,middle),{reserve(e)});
        require_all(path,"interior "+to_string(i));

        auto one=join(qs,bits(trees,0));
        auto two=join(one,bits(trees,0));
        auto split=products(one,apply_rows(trees,reserve),[](const auto &a,const auto &b){
            auto z=merge_at_root(a,b);
            z.t=1;
            return z;
        });
        Family all=one;
        for (const auto &z:two) add_ac(all,z);
        for (const auto &z:split) add_ac(all,z);
        auto left=join(ps,all);
        for (const auto &r:left) for (const auto &y:trees) assert(accept(after_leaf(r,y)));
        cout<<"beyond leaf "<<i<<" products "<<left.size()*trees.size()<<endl;
    }

    void run() {
        start();
        for (int i:{0,2}) {
            triangle(i);
            for (int mode:{0,1,2,3,4})
                for (int j:{0,1,2}) if (mode<2 || j!=2) avoid(mode,i,j);
            peel(i);
            for (int mode:{0,1,2}) require_bridge(mode,i);
            high_three(i);
            high_two(i);
        }
        cout<<"pass "<<frozen<<" size "<<basis.size()<<" extra "<<extra.size()<<endl;
    }
};
}
int main(int argc,char **argv) {
    assert(argc==3);
    build_rules();
    ContactGraphs g;
    ifstream a(argv[1]),b(argv[2]);
    g.read(a,b);
    positive_limit=12;
    Optional proof(g);
    proof.run();
    proof.freeze();
    proof.run();
}
