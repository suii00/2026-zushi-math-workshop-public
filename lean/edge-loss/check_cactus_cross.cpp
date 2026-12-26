// A root in the cactus component, possibly on a common block with p.
// See CactusCross.md. The earlier cactus verification is run in full.
#define CHECK_CACTUS_LOCAL
#include "check_cactus_all.cpp"

namespace {
bool proper(const Profile &z) { return z.v[0]==missing; }

// Generate a family for passing from the apex to an arbitrary number
// of bridge steps in the component without the apex.
Family path_family(const Family &f,const Family &seed) {
    Family seen, recent=seed;
    for (const auto &p:seed) add_ac(seen,p);
    for (;;) {
        Family next;
        for (const auto &b:recent) for (const auto &a:f) {
            auto z=merge_at_root(a,b);
            if (!covers(seen,z)) add_ac(next,z);
        }
        if (next.empty()) return seen;
        for (const auto &p:next) add_ac(seen,p);
        recent=std::move(next);
    }
}

bool path_check(const Family &f) {
    Family seed;
    for (const auto &a:f) add_ac(seed,lift_B(a,a.t));
    auto closed=path_family(f,seed);
    for (const auto &p:f)
        if (!covers(closed,lift_B(p,p.t))) return false;
    size_t total=0;
    for (const auto &a:f) for (const auto &b:closed) {
        auto z=merge_at_root(a,b);
        if (!covers(closed,z) || (proper(a) && !good(z))) return false;
        ++total;
    }
    cout<<"optional seeds "<<seed.size()<<" profiles "<<closed.size()
        <<" joins "<<total<<'\n';
    return true;
}

// At a mandatory root of degree at least two, use an incident
// bridge, or cut the first edge of a cycle away from that root.
Family with_branches(const Family &f) {
    Family dropped,left,out;
    for(const auto &q:f)add_ac(dropped,drop_full(q));
    for(const auto &p:f)if(p.t){
        if(proper(p))for(const auto &r:f)if(!r.t)
            add_ac(out,merge_at_root(p,r));
        for(const auto &q:dropped)add_ac(left,merge_at_root(p,q));
    }
    for(const auto &p:left)for(const auto &r:f)if(!r.t){
        auto z=merge_at_root(p,r);
        z.t=1;
        add_ac(out,z);
    }
    return out;
}

bool close_check(const Family &f) {
    Family lifted;
    for (const auto &p:f) add_ac(lifted,lift_B(p,0));
    for (const auto &p:f) if (!covers(lifted,lift_B(p,0))) return false;
    for (const auto &p:lifted) for (const auto &x:f) if (proper(x)) {
        if (!good(merge_at_root(x,p))) return false;
    }
    auto heavy=with_branches(f);
    Family safe=f;
    size_t exceptions=0, tests=0, pairs=0;
    for (const auto &p:lifted) {
        Family unsure;
        for (const auto &a:f) {
            auto t=merge_at_root(a,p);
            if (covers(safe,t)) continue;
            bool works=true;
            for (const auto &x:f) if (proper(x)) {
                if (!good(merge_at_root(x,t))) { works=false; break; }
            }
            if (works) add_ac(safe,t);
            else {
                unsure.push_back(a);
                for (const auto &x:f) if (!x.t&&!good(merge_at_root(x,t))) return false;
                for (const auto &x:heavy) if (!good(merge_at_root(x,t))) return false;
            }
        }
        exceptions+=unsure.size();
        // The exception sets are per p. Test only pairs with both
        // orientations still undecided, using the actual root profile.
        for (const auto &a:unsure) for (const auto &b:unsure) {
            auto left=merge_at_root(a,p), right=merge_at_root(b,p);
            ++pairs;
            for (const auto &x:f) {
                ++tests;
                if (good(merge_at_root(merge_at_root(x,b),left))) continue;
                if (good(merge_at_root(merge_at_root(x,a),right))) continue;
                if (good(merge_at_root(merge_at_root(x,left),b))) continue;
                if (good(merge_at_root(merge_at_root(x,right),a))) continue;
                return false;
            }
        }
    }
    for (const auto &q:safe) for (const auto &x:f)
        if (proper(x) && !good(merge_at_root(x,q))) return false;
    cout<<"heavy "<<heavy.size()<<endl;
    cout<<"lifted "<<lifted.size()<<" safe "<<safe.size()
        <<" exceptions "<<exceptions<<" pairs "<<pairs<<" tests "<<tests<<'\n';
    return true;
}
} // namespace

int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    return close_check(f) && path_check(f) ? 0 : 1;
}
