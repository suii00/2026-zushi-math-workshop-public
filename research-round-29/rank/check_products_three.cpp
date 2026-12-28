// ProductsFromThree.md. Keep only the exterior prices not already
// discharged by every rank-three input. Recut afresh for each such price.
#include "../../lean/edge-loss/rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "../../lean/edge-loss/check_cactus_ears.cpp"
#include "../../lean/edge-loss/stem_groups.hpp"
#include "../../lean/edge-loss/root_patch.hpp"
#include "../../lean/edge-loss/Rank29Prices.hpp"

namespace {
struct Inputs {
    Family rows[4];
    const Profile e=leaf();
    rank29::Prices need;

    explicit Inputs(const string &dir) {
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

    void filter(const rank29::Prices &all) {
        vector<int> left(rows[3].size());
        int optional=0;
        for (const auto &c:all) {
            bool used=false;
            for (size_t i=0;i<left.size();++i) if (!c.pass(rows[3][i])) {
                used=true;
                left[i]=1;
            }
            if (used) {
                need.push_back(c);
                optional+=!c.t;
            }
        }
        cout<<"remaining prices "<<need.size()<<" optional "<<optional
            <<" input profiles "<<count(left.begin(),left.end(),1)<<endl;
    }
    bool pass(const Profile &p) const {
        for (const auto &c:need) if (!c.pass(p)) return false;
        return true;
    }

    // A bridge at the root, excluding a leaf root.
    void bridge() const {
        long n=0;
        for (int i=0;i<=3;++i)
            for (const auto &p:rows[i]) if (large(p)) for (const auto &q:rows[3-i]) {
                assert(pass(merge_at_root(p,q)));
                ++n;
            }
        cout<<"bridges "<<n<<endl;
    }

    // The root is optional. Omit all but one edge to one component.
    void optional() const {
        long n=0;
        for (int i=0;i<=2;++i)
            for (const auto &p:rows[i]) for (const auto &q:rows[2-i]) if (large(q)) {
                auto v=merge_at_root(p,q);
                assert(pass(lift_B(v,v.t)));
                ++n;
            }
        cout<<"optional "<<n<<endl;
    }

    // The root is mandatory. The arm is rooted at the deleted neighbour.
    static Profile attach(const Profile &p,const Profile &q) {
        assert(p.t);
        auto z=merge_at_root(p,reserve(q));
        z.t=1;
        return z;
    }
    void mandatory() const {
        long n=0;
        int rem=0;
        for (int i=0;i<=2;++i)
            for (const auto &p:rows[i]) if (large(p) && p.t)
                for (const auto &q:rows[2-i]) {
                    ++n;
                    if (pass(attach(p,q))) continue;
                    assert(i==2 && !large(q));
                    ++rem;
                }
        cout<<"mandatory "<<n<<" recut "<<rem<<endl;
    }

    // The removed neighbour is a singleton arm; recut the remaining P.
    void recut() const {
        long lone=0,patches=0,bridges=0,n=0,paired=0;
        RootPatch patch(2,0,{{0,1}},{0},1);
        for (const auto &v:rows[2]) if (!v.t) {
            ++lone;
            auto a=attach(merge_at_root(e,v),e);
            if (!pass(a)) {
                ++patches;
                assert(pass(max_v(a,patch.use(v,1,1),1)));
            }
        }
        for (int i=0;i<=2;++i)
            for (const auto &a:rows[i]) if (large(a) && a.t)
                for (const auto &q:rows[2-i]) if (!q.t) {
                    assert(pass(attach(merge_at_root(a,q),e)));
                    ++bridges;
                }
        for (int i=0;i<=1;++i)
            for (const auto &a:rows[i]) if (large(a) && a.t)
                for (const auto &q:rows[1-i]) {
                    ++n;
                    auto b=attach(attach(a,q),e);
                    if (pass(b)) continue;
                    assert(!large(q));
                    auto z=shift_v(merge_at_root(merge_at_root(a,e),e),-1);
                    z.t=1;
                    assert(pass(max_v(z,b,1)));
                    ++paired;
                }
        cout<<"leaf "<<lone<<" patches "<<patches<<" bridge "<<bridges
            <<" second cut "<<n<<" paired "<<paired<<endl;
    }
};
} // namespace

int main(int argc,char **argv) {
    assert(argc==2);
    build_rules();
    positive_limit=12;
    Inputs g(argv[1]);
    rank29::Certificate cert(g.rows[2]);
    cert.report();
    g.filter(cert.prices);
    g.bridge();
    g.optional();
    g.mandatory();
    g.recut();
}
