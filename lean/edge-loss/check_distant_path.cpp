// A decorated path between two vertices whose deletion leaves cacti.
// See DistantPath.md. Reuse the complete CactusStems certificate.
#define main cactus_stems_entry
#include "check_cactus_stems.cpp"
#undef main

namespace {
Profile link_at(const Profile& x, const Profile& y) { return merge_at_root(x,y); }

// A conflict between u and the other component costs at most two jumps,
// but only one if p is empty and q is bare. Keep these promises together.
using Reserve = pair<Profile,Profile>;
Reserve reserve_at_u(const Profile& u) {
    auto once = shift_v(max_v(drop_full(u),shift_v(u,-1),0),u.t);
    auto e = leaf();
    return {link_at(e,lift_B(u,u.t)), link_at(e,once)};
}

Profile cut_at_u(const Profile& left, const Reserve& right) {
    return max_v(link_at(left,right.first),drop_full(link_at(left,right.second)),0);
}

struct PathProof {
    const Family& f;
    Family core, arms[2], rich, bare;
    Family candidates, hard;
    size_t split_a = 0, split_c = 0, both = 0;

    explicit PathProof(const Family& base, const Family& extra) : f(base) {
        for (const auto& z : f) if (nonsingleton(z)) add_ac(core,z);
        for (const auto& z : extra) add_ac(core,z);
        // All one-edge extensions, separated by the decoration of the new root.
        for (const auto& q : f) for (const auto& z : core) {
            auto h = link_at(q,z);
            add_ac(arms[h.t],h);
            if (!nonsingleton(q)) add_ac(bare,h);
            else if (q.t) add_ac(rich,h);
        }
        cout << "core " << core.size() << " arms " << arms[0].size() << ' '
             << arms[1].size() << " rich " << rich.size() << " bare " << bare.size() << endl;
    }

    // A heuristic chooses which competing cuts to combine. At the end
    // we check every resulting candidate under arbitrary bridge extensions.
    bool promising(const Profile& z) const {
        static const auto paths = [] {
            vector<vector<int>> rows{
                {486}, {486,116,486}, {486,188,486}, {486,194,486}, {486,486,486},
                {486,73,486,188,486}, {486,139,486,188,486}, {486,486,486,188,486,188,486}
            };
            vector<int> row(45,486);
            row.insert(row.end(),{1,486,188,486});
            rows.push_back(row);
            row.insert(row.begin(),445);
            rows.push_back(row);
            return rows;
        }();
        if (!good(z)) return false;
        for (const auto& path : paths) {
            auto w = z;
            for (int i : path) w = link_at(f.at(i),w);
            if (!good(w)) return false;
        }
        return true;
    }

    void use(const Profile& z) {
        if (!covers(f,z)) add_ac(candidates,z);
    }

    // Mandatory p. If the first cut looks insufficient, also cut at p.
    void mandatory(const Family& ps) {
        Family left, paid, first, via;
        for (const auto& p : ps) for (const auto& s : arms[0]) add_ac(left,link_at(p,s));
        for (const auto& q : f) add_ac(paid,lift_B(q,0));
        for (const auto& r : left) for (const auto& q : paid) {
            auto z = link_at(r,q);
            z.t = 1;
            add_ac(first,z);
        }
        for (const auto& z : first) {
            if (promising(z)) use(z);
            else {
                ++split_a;
                if (via.empty()) {
                    for (const auto& p : ps) for (const auto& h : arms[0])
                        add_ac(via,lift_B(link_at(p,h),0));
                }
                for (const auto& v : via) use(max_v(z,v,1));
            }
        }
    }

    // Optional p. At least one of q,v has a nonsingleton decoration,
    // or the decoration at p is nonsingleton and p is mandatory within it.
    void ordinary(const Family& ps, int type) {
        Family out;
        for (const auto& p : ps) {
            auto second = [&](const Profile& h) {
                add_ac(out,lift_B(link_at(p,h),p.t*(1-h.t)));
            };
            for (const auto& h : rich) second(h);
            if (type == 1) for (const auto& h : bare) second(h);
            if (type != 2) for (const auto& h : arms[0]) second(h);
        }
        if (type == 2) {
            Family left, paid;
            for (const auto& s : arms[1]) add_ac(left,link_at(leaf(),s));
            for (const auto& q : f) if (!q.t) add_ac(paid,lift_B(q,0));
            for (const auto& r : left) for (const auto& q : paid)
                add_ac(out,link_at(r,q));
        }
        for (const auto& z : out) use(z);
    }

    // Only for the competing bounds in the bare case.
    bool accept(const Profile& z) {
        if (covers(f,z) || covers(hard,z)) return true;
        if (!promising(z)) return false;
        add_ac(hard,z);
        return true;
    }

    // h = j = 1. Here u is either an endpoint or a further internal vertex.
    bool compete(const Family& ps, const Family& left, const Profile& u, bool endpoint) {
        Family first, need;
        auto reserve = reserve_at_u(u);
        for (const auto& r : left) add_ac(first,cut_at_u(r,reserve));
        for (const auto& z : first) if (!accept(z)) need.push_back(z);
        if (need.empty()) return true;
        ++split_c;
        Family hs, via;
        const auto e = leaf();
        if (endpoint) {
            for (const auto& t : f) if (nonsingleton(t)) {
                auto s = link_at(u,t);
                add_ac(hs,link_at(e,lift_B(s,s.t)));
            }
        } else {
            for (const auto& t : core) {
                auto s = link_at(u,t);
                if (!s.t) add_ac(hs,link_at(e,s));
            }
        }
        if (hs.empty()) return false;
        for (const auto& p : ps) for (const auto& h : hs)
            add_ac(via,lift_B(link_at(p,h),0));
        for (const auto& b : via) if (!accept(b))
            for (const auto& a : need) if (!accept(max_v(a,b,0))) return false;
        return true;
    }

    bool two_bare(const Family& ps, int type) {
        Family easy, left[2];
        const auto e = leaf();
        for (const auto& p : ps) {
            for (const auto& t : bare) add_ac(t.t ? left[0] : easy,link_at(p,t));
            for (const auto& w : f) {
                auto t = link_at(e,w);
                add_ac(t.t ? left[1] : easy,link_at(p,t));
            }
        }
        // j = 0 in one of the two orientations.
        Family out;
        for (const auto& u : f) {
            auto reserve = reserve_at_u(u);
            for (const auto& r : easy) add_ac(out,cut_at_u(r,reserve));
        }
        for (const auto& z : out) use(z);

        // j = h = 1. A failed orientation is allowed only for a bare p and
        // an internal bare u. If both fail, the opposite w is also bare.
        for (const auto& u : f) {
            if (!compete(ps,left[1],u,true)) return false;
            if (compete(ps,left[0],u,false)) continue;
            if (type != 2 || nonsingleton(u)) return false;
            ++both;
            Family tight;
            for (const auto& z : core) if (z.t)
                add_ac(tight,link_at(e,link_at(e,link_at(e,z))));
            if (tight.empty() || !compete(ps,tight,u,false)) return false;
        }
        return true;
    }

    bool start() {
        for (int type : {2,0,1}) {
            Family ps;
            for (const auto& p : f) if ((nonsingleton(p) ? p.t : 2) == type)
                add_ac(ps,p);
            if (type) mandatory(ps);
            ordinary(ps,type);
            if (type != 1 && !two_bare(ps,type)) return false;
        }
        for (const auto& z : hard) use(z);
        cout << "second cuts " << split_a << ' ' << split_c << " both bare " << both
             << " initial " << candidates.size() << endl;
        return true;
    }

    bool close() const {
        Family extra = candidates, old;
        for (;;) {
            auto cur = extra;
            for (const auto& z : cur) if (!covers(old,z)) {
                if (!good(z)) return false;
                for (const auto& p : f) {
                    auto v = link_at(p,z);
                    if (!covers(f,v)) add_ac(extra,v);
                }
            }
            if (all_of(extra.begin(),extra.end(),[&](const auto& z) { return covers(cur,z); }))
                break;
            old = std::move(cur);
        }
        // Recheck coverage with no freshness test, no heuristic and no growth.
        auto covered = [&](const Profile& z) { return covers(f,z) || covers(extra,z); };
        for (const auto& z : candidates) if (!covered(z)) return false;
        for (const auto& z : extra) {
            if (!good(z)) return false;
            for (const auto& p : f) if (!covered(link_at(p,z))) return false;
        }
        cout << "extra " << extra.size() << " stem_pairs " << f.size()*extra.size() << endl;
        return true;
    }
};
} // namespace

#ifndef CHECK_LOOP_PATH
int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    sort(f.begin(),f.end(),[](const auto& a,const auto& b) {
        return tie(a.t,a.v) < tie(b.t,b.v);
    });
    Certificate c(f);
    if (!c.start() || !c.close() || !c.verify()) return 1;
    PathProof proof(f,c.extra);
    return proof.start() && proof.close() ? 0 : 1;
}
#endif
