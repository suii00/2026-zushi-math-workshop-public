// All rank-four graphs with the specified root in their 2-core.
// See RankFourInside.md and RankThreeTables.md.
#include "rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"

namespace {
bool large(const Profile &p) { return p.v[0]==missing; }

struct Verification {
    Family cactus,trees,k,l;

    void load(istream &in) {
        int rank,words,fields,blank;
        assert(in >> rank >> words >> fields >> blank);
        assert(rank==3 && words==W && fields==N && blank==missing);
        rank_three::read(in,cactus,487);
        rank_three::read(in,trees,222);
        rank_three::read(in,k,8969);
        rank_three::read(in,l,11657);
        in >> ws;
        assert(in.eof());
        assert(rank_three::pack(trees)==rank_three::pack(find_tree_family()));
        for (const auto *f:{&k,&l}) for (const auto &z:*f)
            assert(large(z) && good(z));
    }

    // A single bridge into one non-cactus component, with a nontrivial
    // cactus on the near side.
    void bridge() const {
        size_t count=0;
        for (const auto &p:cactus) if (large(p)) for (const auto &h:l) {
            assert(good(merge_at_root(p,h)));
            ++count;
        }
        cout << "bridge " << count << endl;
    }

    // The root and its attached tree are P. The far component H has
    // precisely two contacts. A mandatory singleton parent is handled below.
    void first_cut() const {
        size_t optional=0,mandatory=0;
        for (const auto &p:trees) for (const auto &h:l) {
            auto z=merge_at_root(p,h);
            assert(good(lift_B(z,z.t)));
            ++optional;
            if (z.t && large(p)) {
                assert(good(lift_B(z,0)));
                ++mandatory;
            }
        }
        cout << "first optional " << optional << " mandatory " << mandatory << endl;
    }

    // Cut at q, not at the designated root. The other contact v is
    // optional in S. S and Q are independent choices with the stated ranks.
    static void second_cut(const Family &s,const Family &q,bool allow_single) {
        Family left,right;
        for (const auto &y:s) if (!y.t) add_ac(left,merge_at_root(leaf(),y));
        for (const auto &z:q) if (allow_single || large(z))
            add_ac(right,max_v(drop_full(z),shift_v(z,-2),z.t));
        for (const auto &p:left) for (const auto &r:right)
            assert(good(merge_at_root(p,r)));
        cout << "second " << left.size() << " by " << right.size()
             << " checks " << left.size()*right.size() << endl;
    }

    // Replace a root D in P by U(x,q), (a,r,x), U(x,q).
    // Q uses DD, R uses U. P ends with x vacant.
    static int interleaved(const Profile &p,const Profile &q,const Profile &r) {
        int a=max(p.v[index_of("D_")],p.v[index_of("DD_")]);
        int b=q.v[index_of("DD")], c=r.v[index_of("U")];
        if (a==missing || b==missing || c==missing) return missing;
        return a+b+c+10+5*p.t*max(q.t,r.t);
    }

    void two_bridges() const {
        Family first;
        for (const auto &p:trees) for (const auto &h:k) add_ac(first,merge_at_root(p,h));
        // The final family, with no freshness or search test.
        for (const auto &p:trees) for (const auto &h:k)
            assert(covers(first,merge_at_root(p,h)));
        Family possible;
        size_t misses=0;
        for (const auto &h:k) {
            bool again=false;
            for (const auto &v:first) if (!good(merge_at_root(v,h))) {
                again=true;
                ++misses;
            }
            if (again) possible.push_back(h);
        }
        cout << "two bridges first " << first.size() << " pairs " << first.size()*k.size()
             << " weak " << misses << " right " << possible.size() << endl;
        size_t swaps=0,both=0;
        int least=1000;
        for (size_t i=0; i<possible.size(); ++i) for (size_t j=i; j<possible.size(); ++j) {
            const auto &q=possible[i], &r=possible[j];
            for (const auto &p:trees) {
                ++swaps;
                if (good(merge_at_root(merge_at_root(p,q),r))) continue;
                if (good(merge_at_root(merge_at_root(p,r),q))) continue;
                ++both;
                int score=max(interleaved(p,q,r),interleaved(p,r,q));
                assert(score>=0);
                least=min(least,score);
            }
        }
        cout << "orders " << swaps << " interleaved " << both
             << " min_margin " << least << endl;
    }
};
} // namespace

int main() {
    build_rules();
    Verification test;
    test.load(cin);
    test.bridge();
    test.first_cut();
    test.second_cut(test.l,test.trees,true);
    test.second_cut(test.k,test.cactus,false);
    test.two_bridges();
}
