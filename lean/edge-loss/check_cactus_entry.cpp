// Independent extension of the optional case in CactusCross.md.
// Run the ordinary cactus certificate first.
#define CHECK_CACTUS_LOCAL
#include "check_cactus_all.cpp"

namespace {
struct Entries {
    Family seed, initial, deep, all, mandatory;
    const Family &f;

    explicit Entries(const Family &family):f(family) {}

    void generate() {
        for (const auto &p:f) add_ac(seed,lift_B(p,p.t));
        for (const auto &a:f) for (const auto &p:seed) {
            auto z=merge_at_root(a,p);
            add_ac(initial,z);
            if (a.v[0]==missing) add_ac(deep,z);
        }
        Family recent=initial;
        for (;;) {
            Family next;
            for (const auto &a:f) for (const auto &q:recent) {
                auto z=merge_at_root(a,q);
                if (!covers(deep,z)) add_ac(next,z);
            }
            if (next.empty()) break;
            for (const auto &z:next) add_ac(deep,z);
            recent=std::move(next);
        }
        all=initial;
        for (const auto &q:deep) add_ac(all,q);
        for (const auto &a:f) if (a.t) for (const auto &q:all) if (!q.t)
            add_ac(mandatory,merge_at_root(a,q));
    }

    // An occupied root can itself be cleared with a final D for one move.
    // Keeping a closing edge absent raises the nominal alpha by z.t.
    static bool root_repair(const Profile &z) {
        auto need=[&](int i){ return fee[i/2] + 5*(1-(i&1)-z.t); };
        for (int i=0;i<S;++i) if (z.v[i]>=need(i)) return true;
        for (int k=S;k<N;++k) {
            auto [i,j]=slots[k-S];
            if (z.v[k]>=need(i)+need(j)) return true;
        }
        return false;
    }

    bool verify() const {
        for (const auto &p:f) if (!covers(seed,lift_B(p,p.t))) return false;
        for (const auto &a:f) for (const auto &p:seed) {
            auto z=merge_at_root(a,p);
            if (!covers(initial,z) || (a.v[0]==missing && !covers(deep,z)))
                return false;
        }
        for (const auto &q:initial) if (!covers(all,q)) return false;
        for (const auto &q:deep) if (!covers(all,q)) return false;
        for (const auto &a:f) for (const auto &q:all) {
            auto z=merge_at_root(a,q);
            if (!covers(deep,z)) return false;
            if ((a.v[0]==missing || !z.t) && !good(z)) return false;
            if (z.t && !covers(mandatory,z)) return false;
        }
        for (const auto &a:f) for (const auto &q:deep)
            if (!root_repair(merge_at_root(a,q))) return false;
        for (const auto &q:mandatory) for (const auto &p:seed)
            if (!good(merge_at_root(q,p))) return false;
        cout<<"seed "<<seed.size()<<" initial "<<initial.size()
            <<" deep "<<deep.size()<<" all "<<all.size()
            <<" mandatory "<<mandatory.size()<<'\n';
        cout<<"ordinary "<<f.size()*all.size()
            <<" final_D "<<f.size()*deep.size()
            <<" cycle_arm "<<mandatory.size()*seed.size()<<'\n';
        return true;
    }
};
} // namespace

int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    Entries entries(f);
    entries.generate();
    return entries.verify()?0:1;
}
