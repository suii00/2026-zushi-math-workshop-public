// Two degree-two contacts with a connected remainder. See CyclePair.md.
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

    // U=W=point, uv present. U(p,q), (v,u,q), (w,q,p), L(p,q)
    // implements D at v and leaves p empty. Finish the D trace in V.
    Profile adjacent(const Head &h,const Profile &v) const {
        auto z=assembled(h,v);
        int a=index_of("D"),b=index_of("UL_");
        if (v.v[a]!=missing) {
            int gain=v.v[a]+4;
            z.v[b]=max(z.v[b],gain);
            z.v[b-1]=max(z.v[b-1],gain);
            z.normalize();
        }
        return z;
    }

    void cactus_cases() {
        // At least one of U,W has two or more vertices. Allow both
        // neighbours of q to have arbitrarily many outgoing edges.
        auto heads=prepare_all(f,f,3,true);
        require_pairs(heads,bits(f,1),"nontrivial side");

        // U=W=point. At most one neighbour has multiple outgoing edges.
        require_pairs({prepare(e,e,2)},bits(f,1),"two points");

        // U=W=point and both can have multiple outgoing edges.
        auto h=prepare(e,e,3);
        auto near=apply_rows(types(f,1),[&](const auto &v){return adjacent(h,v);});
        require_roots(near,"uv present");
        auto x=bits(f,0);
        require_pairs({h},join(types(f,1),x),"bridge at v");
        // On a cycle use both the cactus table and a cut beside v.
        Family need;
        for (const auto &v:types(f,1)) if (!at_root(assembled(h,v))) need.push_back(v);
        auto cycle=products(join(bits(f,1),x),apply_rows(f,reserve),mandatory);
        assert(!cycle.empty());
        for (const auto &a:need) for (const auto &b:cycle)
            assert(at_root(assembled(h,max_v(a,b,1))));
        cout<<"cycle at v "<<need.size()<<" by "<<cycle.size()<<endl;
        cout<<"cactus heads "<<heads.size()<<endl;
    }

    void theta_case() {
        // V contains the theta core. Remove the branch of a neighbour
        // of v. In the second group both neighbours are leaves of V-v.
        auto heads=prepare_all(trees,trees,2,false);
        auto one=products(bits(f,0),large_rows(trees),[&](const auto &x,const auto &a) {
            return branches(x,reserve(a));
        });
        auto two=apply_rows(types(f,1),[&](const auto &a){
            return mandatory(merge_at_root(e,merge_at_root(e,a)),reserve(e));
        });
        require_pairs(heads,one,"theta nontrivial branch");
        require_pairs(heads,two,"theta two leaves");
        cout<<"theta heads "<<heads.size()<<endl;
    }

    void run() {
        cactus_cases();
        theta_case();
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
