// Nonleaf.md. The input tables and the 17-word bridge rules of Round 28.
// No table for rank four is used by this program.
#define CHECK_SECOND_CUT
#include "../../lean/edge-loss/check_two_step_parent.cpp"

namespace {
// Credits for the two and three possible origins of conflicts at b.
// Reconstructed independently from the moves by check_nonleaf_small.py.
constexpr Credits two[3]={
    {-1,4,4,4,-6,4,-6,-6,9,9,9,9,4,4,-16,-11,-1,-1,-1,-1,-11,-11,
     -41,-36,-11,-11,-6,-6,-11,-6,-26,-21,-6,-1},
    {-5,5,0,0,-5,5,-5,-5,10,10,5,5,0,5,-15,-10,0,0,0,0,-10,-10,
     -40,-35,-10,-10,-5,-5,-15,-5,-25,-20,-5,0},
    {-4,6,1,1,-4,6,-4,-4,11,11,6,6,1,6,-14,-9,1,1,1,1,-9,-9,
     -39,-34,-9,-9,-4,-4,-14,-4,-24,-19,-4,1}
};
constexpr Credits three[3]={
    {0,5,0,5,-5,0,-15,-10,5,5,5,5,5,5,-10,-10,0,0,0,5,-5,-5,
     -35,-35,-10,-5,-15,-10,-10,-10,-20,-20,0,0},
    {1,6,1,6,-4,1,-14,-9,6,6,6,6,6,6,-9,-9,1,1,1,6,-4,-4,
     -34,-34,-9,-4,-14,-9,-14,-9,-19,-19,1,1},
    {2,7,2,7,-3,2,-13,-8,7,7,7,7,7,7,-8,-8,2,2,2,7,-3,-3,
     -33,-33,-8,-3,-13,-8,-13,-8,-18,-18,2,2}
};

struct Test {
    F g[4],prices;
    const P e=leaf();
    array<P,3> star;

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
        assert(weaker(g[0][0],e) && weaker(e,g[0][0]));
        for (size_t i=1;i<g[0].size();++i) assert(large(g[0][i]));
        for (const auto &t:g[0]) add_ac(prices,price(t));
        for (const auto &t:g[0]) assert(covers(prices,price(t)));
        assert(prices.size()==19);
        P p=e;
        for (auto &c:star) {
            c=price(p);
            p=M(p,e);
        }
    }

    // Q consists of z and its private components. If Q is not a singleton
    // we may charge the repairs separately.
    void first() const {
        long count=0;
        for (int k=2;k<=3;++k) for (const auto &a:g[k]) if (large(a) && a.t)
            for (const auto &q:g[3-k]) if (large(q)) {
                auto z=reserve(M(e,obligatory(a,q)));
                ++count;
                for (const auto &c:prices) assert(reaches(z,c));
            }
        cout<<"first nontrivial side "<<count<<endl;
    }

    // Two independent repairs, or at most two moves for both together.
    P both(const P &a) const {
        auto separate=reserve(M(e,obligatory(a,e)));
        auto joint=shift_v(M(e,M(a,e)),-1);
        return max_v(separate,joint,0);
    }

    void trees() const {
        F retry;
        for (const auto &a:g[3]) if (a.t) {
            P z=both(a);
            for (const auto &c:prices) if (!reaches(z,c)) {
                retry.push_back(z);
                break;
            }
        }
        auto enough=[&](const P &t) {
            auto c=price(t);
            for (const auto &z:retry) if (!reaches(z,c)) return false;
            return true;
        };
        for (int i=0;i<222;++i) if (!enough(g[0][i]))
            assert(i==0 || i==1 || i==3);
        long count=0;
        for (const auto &p:g[0]) for (const auto &q:g[0]) {
            ++count;
            P t=M(p,q);
            assert(covers(g[0],t));
            if (enough(t)) continue;
            if (weaker(g[0][1],t)) assert(!large(p) && !large(q));
            if (weaker(g[0][3],t)) {
                assert(&p==&g[0][1] && !large(q));
                for (const auto &u:g[0]) for (const auto &v:g[0]) {
                    P s=M(u,v);
                    if (weaker(p,s) && !enough(M(s,e))) assert(!large(u) && !large(v));
                }
            }
        }
        cout<<"tree review "<<retry.size()<<" products "<<count<<endl;
    }

    bool enough(const P &a,int k) const {
        for (int i=0;i<5;++i) if (bound(a,two[k],i)<0)
            return reaches(both(a),star[k]);
        return true;
    }

    void second() const {
        long bridges=0,cuts=0,leaves=0;
        auto check=[&](const P &a) {
            for (int k=0;k<3;++k) assert(enough(a,k));
        };
        for (const auto &r:g[3]) if (!r.t) {
            ++leaves;
            check(M(e,r));
        }
        for (int i=0;i<=3;++i) for (const auto &p:g[i]) if (p.t && large(p)) {
            for (const auto &q:g[3-i]) if (!q.t) {
                ++bridges;
                check(M(p,q));
            }
            if (i<=2) for (const auto &q:g[2-i]) if (large(q)) {
                ++cuts;
                check(obligatory(p,q));
            }
        }
        cout<<"second leaf "<<leaves<<" bridge "<<bridges<<" cut "<<cuts<<endl;
    }

    void third() const {
        auto check=[&](const P &b) {
            for (int i=0;i<5;++i) if (bound(b,three[0],i)<0) {
                assert(enough(obligatory(b,e),0));
                break;
            }
        };
        long direct=0,bridges=0,cuts=0,leaves=0;
        for (const auto &b:g[2]) if (large(b) && b.t) {
            ++direct;
            for (int k:{1,2}) for (int i=0;i<5;++i) assert(bound(b,three[k],i)>=0);
        }
        for (int i=0;i<=2;++i) for (const auto &p:g[i]) if (p.t && large(p)) {
            for (const auto &q:g[2-i]) if (!q.t) {
                ++bridges;
                check(M(p,q));
            }
            if (i<=1) for (const auto &q:g[1-i]) {
                ++cuts;
                check(obligatory(p,q));
            }
        }
        // If b is a leaf of B and its neighbour a is a leaf of B-b.
        for (const auto &r:g[2]) if (r.t) {
            ++leaves;
            check(M(e,M(e,r)));
        }
        long trees=0;
        for (const auto &p:g[0]) for (const auto &q:g[0])
            if (large(q) && p.t*(1-q.t)==0) {
                ++trees;
                check(M(e,M(p,q)));
            }
        cout<<"third direct "<<direct<<" bridge "<<bridges<<" cut "<<cuts
            <<" leaves "<<leaves<<" last tree "<<trees<<endl;
    }
};
} // namespace

int main(int argc,char **argv) {
    assert(argc==2);
    build_rules();
    positive_limit=12;
    Test test(argv[1]);
    test.first();
    test.trees();
    test.second();
    test.third();
}
