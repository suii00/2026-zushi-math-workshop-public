// TwoContacts.md. All positions of the designated root in the attached
// tree, with an optional nonleaf noncut contact on the rank-four side.
#include "../../lean/edge-loss/rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "../../lean/edge-loss/check_cactus_ears.cpp"
#include "../../lean/edge-loss/stem_groups.hpp"
#include "../../lean/edge-loss/root_patch.hpp"
#include "../../lean/edge-loss/Rank29Crown.hpp"

namespace {
using rank29::Requirements;

struct Proof {
    Family rows[4];
    const Profile e=leaf();
    const RootPatch patch{2,0,{{0,1}},{0},1};
    const RootPatch pair{3,0,{{0,1},{0,2}},{2},-1,true};

    explicit Proof(const string &dir) {
        ifstream a(dir+"/three.rows"),b(dir+"/products.rows");
        int rank,w,n,none;
        assert(a>>rank>>w>>n>>none);
        assert(rank==3 && w==W && n==N && none==missing);
        Family extra;
        rank_three::read(a,rows[1],487);
        rank_three::read(a,rows[0],222);
        rank_three::read(a,extra,8969);
        rank_three::read(a,rows[3],11657);
        rank_three::read(b,rows[2],4168);
        a>>ws;
        b>>ws;
        assert(a.eof() && b.eof());
    }

    // An optional root v in V of rank at most three.
    void optional(const Requirements &req) const {
        long bridges=0,leaves=0,cuts=0;
        for (const auto &w:rows[3]) if (w.t) {
            assert(req.pass(merge_at_root(e,w)));
            ++leaves;
        }
        for (int i=0;i<=3;++i)
            for (const auto &p:rows[i]) if (large(p))
                for (const auto &q:rows[3-i]) if (!p.t || q.t) {
                    assert(req.pass(merge_at_root(p,q)));
                    ++bridges;
                }
        auto cut=[&](const Profile &p,const Profile &q) {
            auto z=merge_at_root(p,q);
            assert(req.pass(lift_B(z,z.t)));
            ++cuts;
        };
        for (int i=0;i<=2;++i)
            for (const auto &p:rows[i]) if (large(p))
                for (const auto &q:rows[2-i]) if (large(q)) cut(p,q);
        for (const auto &q:rows[1]) if (large(q)) cut(e,q);
        cout<<"V leaf "<<leaves<<" bridge "<<bridges<<" cut "<<cuts<<endl;
    }

    // The remaining K is rooted at a compulsory vertex q, rank two.
    void mandatory(const Requirements &req) const {
        long leaves=0,bridges=0,arms=0,patches=0;
        for (const auto &w:rows[2]) if (!w.t) {
            assert(req.pass(merge_at_root(e,w)));
            ++leaves;
        }
        for (int i=0;i<=2;++i)
            for (const auto &p:rows[i]) if (large(p) && p.t)
                for (const auto &q:rows[2-i]) if (!q.t) {
                    assert(req.pass(merge_at_root(p,q)));
                    ++bridges;
                }
        for (const auto &v:rows[1]) if (large(v) && v.t) assert(req.pass(v));
        for (const auto &d:rows[0]) if (!d.t)
            assert(req.pass(lift_B(merge_at_root(e,d),0)));
        // A cut at a neighbour of a degree-two q. The private side
        // contains more than its root, or use a two-point patch.
        for (int i=0;i<=1;++i)
            for (const auto &p:rows[i]) if (large(p) && p.t)
                for (const auto &w:rows[1-i]) if (large(w)) {
                    auto z=merge_at_root(p,reserve(w));
                    z.t=1;
                    assert(req.pass(z));
                    ++arms;
                }
        for (const auto &d:rows[1]) if (!d.t) {
            auto z=merge_at_root(merge_at_root(e,d),reserve(e));
            z.t=1;
            assert(req.pass(max_v(z,patch.use(d,1,1),1)));
            ++patches;
        }
        cout<<"K leaf "<<leaves<<" bridge "<<bridges<<" arm "<<arms
            <<" patch "<<patches<<endl;
    }

    void run() const {
        auto all=rank29::crown(rows[0]);
        Requirements one,two;
        one.reduce(all,patch,rows[3],1,0,0);
        assert(one.inner.empty());
        one.reduce(all,patch,rows[3],0,1,1);
        assert(one.inner.size()==3);
        optional(one);
        two.reduce(one.outer,pair,rows[2],0,1,1);
        assert(two.inner.empty());
        two.reduce(one.outer,pair,rows[2],1,1,1);
        assert(two.inner.size()==2);
        mandatory(two);
    }
};
} // namespace

int main(int argc,char **argv) {
    assert(argc==2);
    build_rules();
    positive_limit=12;
    Proof proof(argv[1]);
    proof.run();
}
