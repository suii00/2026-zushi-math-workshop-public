#pragma once
// Common operations on antichains for two contacts at the entrance point.
namespace {
struct EntryGroups : StemGroups {
    const Family &f,&d,&k,&l,&both;
    const Profile e=leaf();

    EntryGroups(const ContactGraphs &g) : StemGroups(g.trees,g.low),
        f(g.cactus),d(g.theta),k(g.small),l(g.low),both(g.both) {}

    static Family bits(const Family &rows,int bit) {
        Family out;
        for (const auto &z:rows) if (z.t==bit) out.push_back(z);
        return out;
    }
    static Family types(const Family &rows,int type) {
        Family out;
        for (const auto &z:rows) if (kind(z)==type) out.push_back(z);
        return out;
    }
    static Family large_rows(const Family &rows) {
        Family out;
        for (const auto &z:rows) if (large(z)) out.push_back(z);
        return out;
    }
    template<class Fn>
    static Family apply_rows(const Family &rows,Fn fn) {
        Family out;
        for (const auto &z:rows) add_ac(out,fn(z));
        return out;
    }
    template<class Fn>
    static Family products(const Family &left,const Family &right,Fn fn) {
        Family out;
        for (const auto &a:left) for (const auto &b:right) add_ac(out,fn(a,b));
        return out;
    }
    static Family join(const Family &left,const Family &right) {
        return products(left,right,merge_at_root);
    }

    // Pair each still weak row with every possible second bound.
    Family combine(const Family &need,const Family &more) {
        if (need.empty()) return {};
        assert(!more.empty());
        Family out;
        for (const auto &x:need) for (const auto &y:more) {
            assert(x.t==y.t);
            auto z=max_v(x,y,x.t);
            if (!covered(z)) add_ac(out,z);
        }
        return unresolved(out);
    }

    // Keep pq and restore pv afterwards. The bit in the full graph is 0.
    static Family from_h(const Family &ps,const Family &hs) {
        return products(ps,hs,[](const auto &p,const auto &h){
            auto z=merge_at_root(p,h);
            return lift_B(z,z.t);
        });
    }
    // v is a mandatory leaf of H. Cut on the far side of its parent y.
    Profile after_leaf(const Profile &r,const Profile &y) const {
        auto z=merge_at_root(r,merge_at_root(e,lift_B(y,y.t)));
        assert(!z.t);
        if (covered(z)) return z;
        auto a=drop_full(merge_at_root(r,merge_at_root(e,one_step(y))));
        return max_v(z,a,0);
    }

    void require_all(const Family &rows,const string &label) {
        auto left=unresolved(rows);
        cout<<label<<" rows "<<rows.size()<<" unresolved "<<left.size()<<endl;
        assert(left.empty());
    }
};
} // namespace
