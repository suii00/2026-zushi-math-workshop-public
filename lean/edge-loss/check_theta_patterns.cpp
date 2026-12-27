// The eight balanced groups for every rooted theta graph with attached trees.
// See ThetaPatterns.md. Reuse the individual cuts of TwoTheta.md, with
// stronger requirements, extra steps for a mandatory entry and new cutoffs.
#define CHECK_THETA_PATTERNS
#include "check_two_theta.cpp"
#include "root_patch.hpp"

namespace {
struct PatternProof : Anchors {
    using Anchors::Anchors;
    const Profile e=leaf();
    Family excluded; // Optional filter for stronger bridge products, first pass only.

    static bool enough(const Profile &z) {
        return good(z) && best_8pattern(z)>=0;
    }

    // Heuristics for generating a convenient covering family. These numerical
    // probes carry no mathematical claim. No probe is used in the second pass.
    bool repeat(const Profile &w) const {
        if (!w.t) {
            // One troublesome right input in a trial bridge product.
            Profile probe;
            probe.t=1;
            probe.v={missing,missing,0,-8,-8,-8,-3,missing,-5,-5,-3,-5,-13,-13,
                     0,0,-13,-13,missing,missing,0,-8,5,missing,-8,-8,0,-3,-5,-5,
                     0,missing,-8,missing,-8,0,-5,-13,-11,-13};
            return best_8pattern(merge_at_root(e,merge_at_root(w,probe)))>=0;
        }
        auto p=merge_at_root(merge_at_root(e,w),w);
        for (int i=0;i<4;++i) {
            if (!enough(p)) return false;
            p=merge_at_root(e,p);
            if (!enough(p)) return false;
            p=merge_at_root(merge_at_root(e,p),p);
        }
        if (w.v[S+1]>=2 && w.v[2]>=0 && w.v[14]>=0) return true;
        auto z=w;
        for (int i=0;i<16;++i) {
            auto next=merge_at_root(z,w);
            if (!enough(next)) return false;
            if (weaker(z,next)) break;
            z=next;
        }
        return true;
    }
    bool select(const Profile &z) const {
        if (!enough(z)) return false;
        for (const auto &bound:excluded) if (weaker(z,bound)) return false;
        auto a=merge_at_root(e,z),b=merge_at_root(trees.at(1),z),c=merge_at_root(e,a);
        for (const auto &w:{a,b,c,merge_at_root(e,b),merge_at_root(e,c)})
            if (!enough(w)) return false;
        if (!z.t) for (int i:{1,3,4,6,9,42})
            if (best_8pattern(merge_at_root(trees.at(i),z))<0) return false;
        for (int step:{1,2,3}) {
            auto w=z;
            Family seen;
            for (int i=0;i<10 && !covers(seen,w);++i) {
                add_ac(seen,w);
                auto r=merge_at_root(e,w);
                if (step==1) w=merge_at_root(r,w);
                else if (step==2) w=merge_at_root(e,merge_at_root(r,w));
                else w=merge_at_root(w,r);
                if (!enough(w)) return false;
            }
        }
        if (!try_row(z)) return false;
        auto w=z;
        Family seen;
        for (int i=0;i<15 && !covers(seen,w);++i) {
            add_ac(seen,w);
            if (!repeat(w) || (!w.t && !repeat(merge_at_root(trees.at(1),w)))) return false;
            w=merge_at_root(e,w);
        }
        return true;
    }

    Family missing_rows(const Family &input) {
        Family rest;
        for (const auto &z:input) if (!covers(all,z)) {
            if (!frozen && select(z)) add_ac(all,z);
            else add_ac(rest,z);
        }
        return rest;
    }

    // Each single has residue n, each total residue 2n, modulo five.
    Family refine(const Family &input) {
        Family out;
        for (const auto &z:missing_rows(input)) for (int r=0;r<5;++r) {
            auto x=z;
            for (int i=0;i<N;++i) if (x.v[i]!=missing)
                x.v[i]+=((i<S?r:2*r)-x.v[i]+1000)%5;
            x.normalize();
            add_ac(out,x);
        }
        return missing_rows(out);
    }

    // R has bit one. Ignore the edges beyond Q until a final repair.
    static Profile mandatory_join(const Profile &r,const Profile &q) {
        assert(r.t);
        auto z=merge_at_root(r,reserve(q));
        z.t=1;
        return z;
    }
    void mandatory_patterns() {
        Family raw;
        for (const auto &r:parts) if (r.t) for (const auto &q:subtrees)
            add_ac(raw,mandatory_join(r,q));
        assert(missing_rows(raw).empty());
        raw.clear();
        for (const auto &r:parts) if (r.t) add_ac(raw,mandatory_join(r,e));
        auto weak=missing_rows(raw);
        cout<<"mandatory bare "<<raw.size()<<" left "<<weak.size()<<endl;
        if (weak.empty()) return;

        // A nontrivial P. At a branch retain just one of the two
        // remaining contacts, then reserve the repair at p.
        Family via;
        for (const auto &p:subtrees) if (p.t) {
            for (const auto &s:parts) if (!s.t)
                add_ac(via,mandatory_join(merge_at_root(p,s),e));
            for (const auto &s:subtrees) if (!s.t)
                add_ac(via,mandatory_join(lift_B(merge_at_root(p,s),0),e));
        }
        assert(missing_rows(combine(weak,via)).empty());

        // Bare p,q,v. In the first patch allow one additional edge at p.
        RootPatch path(3,0,{{0,1},{0,2}},{1},2);
        RootPatch triangle(3,0,{{0,1},{0,2},{1,2}},{1},2);
        Family attached;
        for (const auto &z:parts) add_ac(attached,lift_B(path.use(z,1,1),0));
        for (const auto &z:subtrees) add_ac(attached,triangle.use(z,1,1));
        assert(missing_rows(combine(weak,attached)).empty());

        // Two components. Retain one contact in each and allow both
        // crossing edges to be restored. At least one is not a singleton.
        Family large_arms;
        for (const auto &x:subtrees) {
            auto z=merge_at_root(e,x);
            add_ac(large_arms,lift_B(z,z.t));
        }
        Family arms=large_arms,both;
        add_ac(arms,lift_B(merge_at_root(e,e),0));
        for (const auto &a:large_arms) for (const auto &b:arms)
            add_ac(both,max_v(merge_at_root(merge_at_root(e,a),b),
                              merge_at_root(merge_at_root(e,b),a),1));
        assert(missing_rows(combine(weak,both)).empty());

        // All components are singletons. The two boards are K4-e and K2,3.
        RootPatch diamond(3,0,{{0,1},{0,2},{1,2}},{1,2});
        RootPatch bipartite(4,0,{{0,1},{0,2},{1,3},{2,3}},{1,2});
        assert(missing_rows(combine(weak,{diamond.use(e,1,1),bipartite.use(e,2,1)})).empty());
    }

    void optional_patterns() {
        size_t cuts=0,late=0;
        for (int a:{0,1,2}) for (int h:{0,1}) {
            auto first=missing_rows(cut_at_p(a,h));
            if (first.empty()) continue;
            for (int mode:{1,2,3}) for (int c:{0,1,2}) if (c || !h) {
                auto second=missing_rows(combine(first,cut_at_q(a,h,mode,c)));
                if (second.empty()) continue;
                cuts+=second.size();
                auto third=refine(combine(second,cut_at_p_again(a,h,mode,c)));
                if (third.empty()) continue;
                late+=third.size();
                assert(h && c==2);
                auto more=mode==2?two_branches(a):beyond_leaf(a,mode);
                assert(refine(combine(third,more)).empty());
                if (mode==3) for (int count:{2,3})
                    assert(refine(combine(third,common_neighbour(a,count))).empty());
            }
        }
        cout<<(frozen?"fixed":"search")<<" third "<<cuts<<" late "<<late
            <<" rows "<<all.size()<<endl;
    }

    void run() {
        assert(positive_limit==8);
        positive_limit=12;
        mandatory_patterns();
        optional_patterns();
        all=close_under_stems(all,trees);
        frozen=true;
        mandatory_patterns();
        optional_patterns();
        int zeros=0;
        for (const auto &z:all) {
            assert(large(z) && enough(z));
            zeros+=best_8pattern(z)==0;
            for (const auto &p:trees) assert(covers(all,merge_at_root(p,z)));
        }
        cout<<"theta "<<all.size()<<" zero bounds "<<zeros
            <<" stem products "<<trees.size()*all.size()<<endl;
    }
};
} // namespace

#ifndef CHECK_THETA_PRODUCTS
int main(int argc,char **argv) {
    assert(argc==2);
    Family cactus;
    assert(check_cactus_all(cactus)==0);
    sort(cactus.begin(),cactus.end(),[](const auto &a,const auto &b) {
        return tie(a.t,a.v)<tie(b.t,b.v);
    });
    auto trees=find_tree_family();
    assert(cactus.size()==487 && trees.size()==222);
    for (const auto &z:cactus) if (large(z)) assert(PatternProof::enough(z));
    for (const auto &z:trees) assert(covers(cactus,z));
    PatternProof proof(trees,cactus);
    proof.run();
    ofstream out(argv[1]);
    assert(out);
    rank_three::write(out,cactus);
    rank_three::write(out,proof.all);
    out.close();
    assert(out);
}
#endif
