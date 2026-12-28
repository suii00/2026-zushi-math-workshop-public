#pragma once
// CactusFromFour.md. p has three contacts and one of them is an
// optional leaf q. Recut at the parent y of q in the theta component.
namespace {
namespace rank29 {
struct LeafRecut {
    const Rows &pending;
    const Rows *family[4];
    const Profile e=leaf();

    LeafRecut(const Rows &need,const Rows &tree,const Rows &cactus,
              const Rows &both,const Rows &low)
        :pending(need),family{&tree,&cactus,&both,&low} {}

    // R contains p, Y contains y. All components incident to p survive
    // in R, so Y contains only y and the components not contacted by p.
    using Pair=pair<Profile,Profile>;
    Pair before(const Profile &y) const {
        assert(y.t);
        return {merge_at_root(e,lift_B(y,1)),merge_at_root(e,one_step(y))};
    }
    void finish(const Profile &r,const Pair &arm) const {
        auto z=merge_at_root(r,arm.first);
        assert(!z.t);
        if (allows(z)) return;
        z=max_v(z,drop_full(merge_at_root(r,arm.second)),0);
        if (allows(z)) return;
        for (const auto &w:pending) {
            assert(!w.t);
            assert(allows(max_v(z,w,0)));
        }
    }

    void main_cut(int i) const {
        vector<Pair> arms;
        auto below=[](const Pair &a,const Pair &b) {
            return weaker(a.first,b.first) && weaker(a.second,b.second);
        };
        for (const auto &y:*family[i]) if (y.t && large(y)) {
            auto z=before(y);
            if (any_of(arms.begin(),arms.end(),[&](const auto &a){return below(a,z);})) continue;
            erase_if(arms,[&](const auto &a){return below(z,a);});
            arms.push_back(z);
        }
        for (const auto &y:*family[i]) if (y.t && large(y)) {
            auto z=before(y);
            assert(any_of(arms.begin(),arms.end(),[&](const auto &a){return below(a,z);}));
        }
        for (const auto &r:*family[3-i]) if (large(r))
            for (const auto &arm:arms) finish(r,arm);
        cout<<"recut "<<i<<" arms "<<arms.size()<<endl;
    }

    void run() const {
        for (int i=0;i<=2;++i) main_cut(i);
        const auto a=before(e);
        for (const auto &r:*family[3]) if (r.t) finish(r,a);
        // A single component of R-p. Keep one edge out of p.
        for (const auto &d:*family[2]) if (large(d)) {
            auto r=merge_at_root(e,d);
            finish(lift_B(r,r.t),a);
        }
        // Two components. Each is joined to p by just one bridge.
        for (int i=0;i<=1;++i) {
            Rows parts;
            for (const auto &p:*family[i]) if (large(p)) {
                auto h=merge_at_root(e,p);
                for (const auto &q:*family[2-i]) if (large(q) && (p.t || q.t))
                    add_ac(parts,merge_at_root(h,q));
            }
            for (const auto &r:parts) {
                assert(!r.t);
                finish(r,a);
            }
            cout<<"recut split "<<i<<" rows "<<parts.size()<<endl;
        }
    }
};
} // namespace rank29
} // namespace
