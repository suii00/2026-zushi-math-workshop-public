// A mandatory apex whose deletion disconnects the cactus forest.
// See CactusDetached.md. Use the same bridge and cycle certificates.
#define CHECK_CACTUS_MEETING
#include "check_cactus_meeting.cpp"

namespace {
struct Detached: Meeting {
    Family exits,side;

    explicit Detached(const Family &a):Meeting(a) {
        g=deep=f;
    }

    // A contact is excluded from the benchmark. Its occupancy in
    // the final position costs up to two moves to repair cut edges.
    static Profile peel(const Profile &q) {return lift_B(q,q.t);}

    // Attach the branches at a bare apex, in either order.
    static Profile two(const Profile &a,const Profile &b) {
        return max_v(M(M(leaf(),a),b),M(M(leaf(),b),a),1);
    }

    // An extra construction when the component T away from the
    // designated root has at least two contacts.
    bool side_table() {
        Family tail;
        for (const auto &p:f) if (!p.t) add_ac(tail,lift_B(M(leaf(),p),0));
        for (const auto &z:tail) for (const auto &q:f) add_ac(side,M(z,peel(q)));
        for (const auto &p:f) if (!p.t) {
            auto z=lift_B(M(leaf(),p),0);
            if (!covers(tail,z)) return false;
            for (const auto &q:f) if (!covers(side,M(z,peel(q)))) return false;
        }
        cout<<"other component "<<tail.size()<<" split "<<side.size()<<endl;
        return true;
    }

    bool routes() {
        size_t base=0,pairs=0,remote=0,twice=0,special=0;
        for (const auto &a:f) if (!a.t) {
            auto z=lift_B(M(leaf(),a),0);
            if (admit(z)) continue;
            ++base;
            for (const auto &p:f) {
                ++pairs;
                auto b=peel(p);
                auto u=two(a,b);
                auto v=lift_B(u,0);
                if (admit(v)) continue;
                // In one case keep the first contact on the route.
                // It can be the exit of a cycle, so check it separately.
                if (&a==&f[18]&&bare(p)) {
                    auto y=M(p,z);
                    if (!admit(y)) return false;
                    if (generating) add_ac(exits,y);
                    if (!covers(exits,y)) return false;
                    ++special;
                    continue;
                }

                // One remaining contact on each side. No apex fee.
                if (!admit(u)) return false;

                // One remaining contact in H, at least two in T.
                for (const auto &r:side) {
                    ++remote;
                    auto w=M(max_v(z,r,1),b);
                    if (!admit(max_v(v,w,1))) return false;
                }

                // At least two contacts still in H. Peel one more
                // and try all six orders at the apex.
                for (const auto &q:f) {
                    ++twice;
                    auto c=peel(q);
                    auto w=max_v(M(u,c),M(two(a,c),b),1);
                    w=max_v(w,M(two(b,c),a),1);
                    if (!admit(lift_B(w,0))) return false;
                }
            }
        }
        cout<<"base "<<base<<" pairs "<<pairs<<" remote "<<remote
            <<" twice "<<twice<<" special "<<special<<endl;
        return true;
    }

    void avoid() {
        // Candidate selection only, unused in the frozen checks.
        Profile p;
        p.t=1;
        p.v={-1000,-1000,-3,-3,-3,-3,2,-1000,-8,-8,-3,-3,-8,-8,-3,-3,-8,-8,-8,-8,
             -3,-3,2,-1000,-3,-3,-3,-3,-3,-3,-3,-1000,-3,-1000,-6,-6,-6,-11,-6,-6};
        declined.push_back(p);
        p.t=0;
        p.v={-1000,-1000,0,0,0,-5,0,0,0,0,0,0,0,-5,0,0,0,-5,0,0,
             0,0,0,0,0,-5,0,0,-5,-5,0,-5,0,-5,-5,0,-5,-5,-5,-5};
        declined.push_back(p);
        p.t=0;
        p.v={-1000,-1000,0,-1,-3,-5,0,-1000,-5,-5,0,-5,-8,-8,8,8,-8,-8,-5,-5,
             8,8,8,-1000,-3,-5,0,-1,-1,-1,0,-1000,-3,-1000,-3,13,13,-8,-5,-10};
        declined.push_back(p);
        p.t=0;
        p.v={-1000,-1000,2,-6,-3,-3,-1,-1000,-3,-3,1,1,-11,-11,5,5,-11,-11,-6,-6,
             2,-3,8,-1000,-3,-3,2,-3,-6,-6,-1,-1000,-6,-1000,1,16,-4,-4,-2,-2};
        declined.push_back(p);
    }

    bool verify() {
        pair_rules();
        if (f.size()!=487||!bare(f[0])||f[18].t) return false;
        if (!ordinary_proof.verify()||!prepare()||!side_table()) return false;
        prepare_coarse();
        avoid();
        if (!routes()||!exit_tests(exits)||!short_trials(exits)) return false;
        for (const auto &p:loaded(g)) add_ac(deep,p);
        Family prev,prev_deep;
        for (int stage=0;stage<24;stage++) {
            auto orig=g;
            auto right=diff(g,prev),fresh=diff(deep,prev_deep);
            if (right.empty()) break;
            if (!short_trials(fresh)||!bridge_tests(right)) return false;
            prev=std::move(orig);
            prev_deep=deep;
            for (const auto &p:loaded(diff(g,prev))) add_ac(deep,p);
        }

        // Check all implications with the candidate families fixed.
        generating=false;
        rescued=trials=final_tests=tris=squares=passed=0;
        for (const auto &p:f) if (!covers(g,p)||!covers(deep,p)) return false;
        for (const auto &q:g) for (const auto &p:f) {
            auto w=M(p,q);
            if (!good(w)||!covers(g,w)||!covers(deep,w)) return false;
        }
        if (!routes()||!exit_tests(exits)||!short_trials(exits)||
            !short_trials(deep)||!bridge_tests(g)) return false;
        cout<<"right "<<g.size()<<" upper "<<deep.size()<<" parents "<<g.size()*f.size()
            <<" long "<<final_tests<<" triangles "<<tris<<" squares "<<squares<<"/"<<passed<<endl;
        return true;
    }
};
}

int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    return Detached(f).verify()?0:1;
}
