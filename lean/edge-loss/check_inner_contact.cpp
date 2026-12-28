// InnerContact.md. Independent numerical audit of all exterior coefficients
// is in check_inner_contact_small.py.
#include "rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"

namespace {
using Costs=array<int,S>;
constexpr Costs twice(array<int,W> a) {
    Costs c{};
    for (int i=0;i<W;++i) c[2*i]=c[2*i+1]=a[i];
    return c;
}
constexpr Costs direct=twice({2,2,2,-13,-3,-8,2,-3,7,2,-23,-18,-8,-13,-3,-8,-3});
constexpr Costs first=twice({-2,3,-2,-2,8,3,3,-7,3,3,-12,-22,-2,-2,-7,-12,-2});
constexpr Costs leaf_site={-1,-1,-6,-1,4,4,-6,-6,-11,-6,-11,-6,-1,4,-1,-1,
    -1,-1,-1,-1,-21,-21,-26,-26,-16,-16,-16,-16,-6,4,-11,-11,-1,-1};
constexpr Costs second={-5,0,-10,-5,0,5,-10,-5,-15,-10,-15,-10,-5,0,0,0,
    -5,0,-5,0,-25,-20,-15,-15,-5,-5,-5,-5,5,5,0,0,-5,0};
constexpr Costs extra=twice({-5,-10,0,-10,-15,-15,-5,0,-5,-5,-25,-15,-5,-5,5,0,-5});

bool enough(const Profile &z,const Costs &c) {
    for (int i=0;i<S;++i) if (z.v[i]+c[i]>=0) return true;
    for (int i=S;i<N;++i) {
        auto [a,b]=slots[i-S];
        if (z.v[i]+c[a]+c[b]>=-1) return true;
    }
    return false;
}

Family read_single(const string &name,size_t size) {
    ifstream in(name);
    Family f;
    rank_three::read(in,f,size);
    in>>ws;
    assert(in.eof());
    return f;
}
struct Check {
    Family trees,cacti,two,three,four,small;
    const Profile e=leaf();
    explicit Check(const string &dir) {
        ifstream in(dir+"/three.rows");
        int rank,words_,fields,no;
        assert(in>>rank>>words_>>fields>>no);
        assert(rank==3 && words_==W && fields==N && no==missing);
        rank_three::read(in,cacti,487);
        rank_three::read(in,trees,222);
        rank_three::read(in,small,8969);
        rank_three::read(in,three,11657);
        in>>ws;
        assert(in.eof());
        assert(rank_three::pack(trees)==rank_three::pack(find_tree_family()));
        two=read_single(dir+"/products.rows",4168);
        four=read_single(dir+"/four.rows",19916);
    }

    // An incident bridge at a mandatory non-leaf.
    long bridge(const Family &left,const Family &right,const Costs &c) const {
        long count=0;
        for (const auto &p:left) if (p.t && p.v[0]==missing)
            for (const auto &q:right) if (!q.t) {
                ++count;
                auto z=merge_at_root(p,q);
                assert(z.t && enough(z,c));
            }
        return count;
    }

    // A neighbour with a nontrivial private part. Restore its omitted edges.
    long cut(const Family &left,const Family &right,const Costs &c) const {
        long count=0;
        Family parts;
        for (const auto &q:right) if (q.v[0]==missing)
            add_ac(parts,max_v(drop_full(q),shift_v(q,-2),q.t));
        for (const auto &p:left) if (p.t && p.v[0]==missing)
            for (const auto &q:parts) {
                ++count;
                auto z=merge_at_root(p,q);
                z.t=1;
                assert(enough(z,c));
            }
        return count;
    }

    void general() const {
        auto a=bridge(trees,four,direct)+bridge(cacti,three,direct)
            +bridge(two,two,direct)+bridge(three,cacti,direct)+bridge(four,trees,direct);
        auto b=cut(three,trees,direct)+cut(two,cacti,direct);
        auto c=bridge(trees,three,first)+bridge(cacti,two,first)
            +bridge(two,cacti,first)+bridge(three,trees,first);
        auto d=cut(two,trees,first)+cut(cacti,cacti,first);
        cout<<"bridges "<<a<<" "<<c<<" cuts "<<b<<" "<<d<<endl;
    }

    void at_most_two() const {
        int a=0,b=0;
        for (const auto &v:three) if (!v.t) {
            ++a;
            assert(enough(v,leaf_site));
        }
        for (const auto &v:small) if (!v.t) {
            ++b;
            assert(enough(v,second));
        }
        cout<<"one neighbour "<<a<<" two neighbours "<<b<<endl;
    }

    void multiple() const {
        int a=0,b=0,c=0,d=0;
        auto try_single=[&](const Profile &v) {
            assert(!v.t && enough(lift_B(merge_at_root(e,v),0),first));
        };
        for (const auto &p:cacti) if (p.t && p.v[0]==missing)
            for (const auto &q:trees) if (!q.t) {
                ++a;
                assert(enough(lift_B(merge_at_root(p,q),0),first));
            }
        for (const auto &v:trees) if (!v.t) {
            ++b;
            try_single(v);
        }
        for (const auto &p:cacti) for (const auto &q:trees) {
            if (!p.t || q.t) {
                ++c;
                try_single(merge_at_root(p,q));
            }
            if (!q.t || p.t) {
                ++c;
                try_single(merge_at_root(q,p));
            }
        }
        // Root at the degree-two point left by deleting a nonadjacent site.
        for (const auto &p:trees) for (const auto &q:trees) {
            if (!p.t && !q.t) continue;
            if (p.v[0]!=missing && q.v[0]!=missing) continue;
            auto u=merge_at_root(merge_at_root(e,p),q);
            auto v=merge_at_root(merge_at_root(e,q),p);
            ++d;
            assert(!u.t && !v.t && enough(max_v(u,v,0),extra));
        }
        cout<<"several components "<<a<<" tree "<<b<<" incident bridge "<<c
            <<" cycle "<<d<<endl;
    }
};
} // namespace

int main(int argc,char **argv) {
    assert(argc==2);
    build_rules();
    Check check(argv[1]);
    positive_limit=12;
    check.general();
    check.at_most_two();
    check.multiple();
}
