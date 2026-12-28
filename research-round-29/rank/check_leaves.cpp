// Leaves.md. Cut at one parent of the two mandatory leaves. Prefer
// the private component with smaller cyclomatic rank.
#define CHECK_SECOND_CUT
#include "../../lean/edge-loss/check_two_step_parent.cpp"
#include "../../lean/edge-loss/root_patch.hpp"

namespace {
struct Test {
    F g[5],costs;
    const P e=leaf();
    explicit Test(const string &dir) {
        ifstream in(dir+"/three.rows");
        int r,w,n,m;
        assert(in>>r>>w>>n>>m);
        assert(r==3 && w==W && n==N && m==missing);
        rank_three::read(in,g[1],487);
        rank_three::read(in,g[0],222);
        F small;
        rank_three::read(in,small,8969);
        rank_three::read(in,g[3],11657);
        in>>ws;
        assert(in.eof());
        TwinInput::read_file(dir+"/products.rows",g[2],4168);
        TwinInput::read_file(dir+"/four.rows",g[4],19916);
        for (const auto &t:g[0]) add_ac(costs,price(t));
        for (const auto &t:g[0]) assert(covers(costs,price(t)));
        assert(costs.size()==19);
    }

    void check(const P &x) const {
        assert(!x.t);
        for (const auto &c:costs) assert(reaches(x,c));
    }

    void same() const {
        RootPatch patch(3,0,{{0,1},{0,2}},{1,2});
        for (const auto &v:g[4]) check(patch.use(v,2-v.t,0));
        cout<<"same parent "<<g[4].size()<<endl;
    }

    P near(const P &a) const {
        auto u=shift_v(reserve(a),a.t);
        u.t=0;
        return M(e,u);
    }

    void distinct(int k) const {
        F left,right;
        for (const auto &a:g[k]) add_ac(left,near(a));
        for (const auto &s:g[4-k]) if (!s.t) add_ac(right,M(e,s));
        for (const auto &a:g[k]) assert(covers(left,near(a)));
        for (const auto &s:g[4-k]) if (!s.t) assert(covers(right,M(e,s)));
        long count=0;
        for (const auto &b:left) for (const auto &c:right) {
            assert(b.t && c.t);
            auto x=M(M(e,b),c),y=M(M(e,c),b);
            assert(!x.t && !y.t);
            check(max_v(x,y,0));
            ++count;
        }
        cout<<"private rank "<<k<<" sides "<<left.size()<<" "<<right.size()
            <<" pairs "<<count<<endl;
    }
};
} // namespace

int main(int argc,char **argv) {
    assert(argc==2);
    build_rules();
    positive_limit=12;
    Test test(argv[1]);
    test.same();
    for (int i=0;i<=2;++i) test.distinct(i);
}
