// A connected cactus and mandatory apex. See CactusLinked.md.
#define CHECK_CACTUS_MEETING
#include "check_cactus_meeting.cpp"

namespace {
struct Linked: Meeting {
    map<Row,Profile> memo;

    explicit Linked(const Family &a):Meeting(a) {
        g=deep=f;
        memo[{}]=leaf();
    }

    // Cut the edges from each removed contact into the remaining
    // cactus. Keep its edge to the apex and allow every attachment order.
    Profile root(const Row &r) {
        if (memo.contains(r)) return memo.at(r);
        Profile z;
        z.t=1;
        for (size_t i=0;i<r.size();i++) {
            if (i&&r[i]==r[i-1]) continue;
            Row v=r;
            v.erase(v.begin()+i);
            const auto &p=f[r[i]];
            z=max_v(z,M(root(v),lift_B(p,p.t)),1);
        }
        memo[r]=z;
        return z;
    }

    bool choices() {
        set<Row> prev{{}};
        for (int d=1;d<=4&&!prev.empty();d++) {
            set<Row> next;
            size_t tried=0;
            for (const auto &r:prev) {
                auto x=root(r),z=lift_B(x,0);
                if (admit(z)) continue;
                bool last=(d==3||d==4)&&admit(x);
                // At d=4 this takes care of an apex with exactly
                // four neighbors. The rest can remove another contact.
                if (d==4&&!last) return false;
                for (int i=d<=3?1:0;i<static_cast<int>(f.size());i++) {
                    if (d<=3&&admit(M(f[i],z))) continue;
                    ++tried;
                    // Exactly three contacts, all apex edges retained.
                    if (d==3&&!last&&!admit(M(f[i],x))) return false;
                    // Four or more marked contacts. If d=4, at least
                    // one further mark remains after this removal.
                    auto a=r;
                    a.push_back(i);
                    sort(a.begin(),a.end());
                    if (!admit(lift_B(root(a),0))) next.insert(a);
                }
            }
            cout<<"stage "<<d<<" prefixes "<<prev.size()<<" cuts "<<tried
                <<" next "<<next.size()<<endl;
            prev=std::move(next);
        }
        return prev.empty();
    }

    void avoid() {
        // Avoid weak candidates only while searching for a closed family.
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
        p.t=0;
        p.v={-1000,-1000,-3,-3,-3,-3,-3,-3,-3,-3,-3,-3,-3,-3,-3,-3,-3,-3,-3,-3,
             -3,-3,-3,-3,-3,-3,-3,-3,-8,-8,-3,-3,-3,-3,-6,-6,-11,-6,-6,-6};
        declined.push_back(p);
        p.t=0;
        p.v={-1000,-1000,-3,-3,-3,-3,2,2,-3,-3,2,2,-3,-3,-3,-3,-3,-3,-3,-3,
             -3,-3,-3,-3,-3,-3,2,2,-8,-8,-3,-3,-3,-3,-6,-6,-11,-6,-1,-1};
        declined.push_back(p);
        p.t=0;
        p.v={-1000,-1000,-3,-3,-3,-3,-3,-3,-3,-3,-3,-3,-3,-3,-3,-3,-3,-3,-3,-3,
             -3,-3,-3,-3,-3,-3,-3,-3,-3,-8,-3,-3,-3,-3,-6,-6,-11,-6,-6,-6};
        declined.push_back(p);
        p.t=0;
        p.v={-1000,-1000,-3,-3,-3,-3,-3,-3,-3,-3,2,-3,-3,-3,-3,-3,-3,-3,-3,-3,
             2,-3,-3,-3,-3,-3,-3,-3,-3,-8,-3,-3,-3,-3,-6,-6,-11,-6,-1,-6};
        declined.push_back(p);
        p.t=1;
        p.v={-1000,-1000,-3,-3,-3,-3,2,-1000,-8,-8,-8,-8,-8,-8,-3,-3,-8,-8,-8,-8,
             -3,-3,2,-1000,-3,-3,-3,-3,-3,-3,2,-1000,-3,-1000,-6,-6,-6,-11,-11,-11};
        declined.push_back(p);
    }

    bool verify() {
        pair_rules();
        if (f.size()!=487||!bare(f[0])) return false;
        if (!ordinary_proof.verify()||!prepare()) return false;
        prepare_coarse();
        avoid();
        if (!choices()) return false;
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
        if (!choices()||!short_trials(deep)||!bridge_tests(g)) return false;
        cout<<"right "<<g.size()<<" upper "<<deep.size()<<" parents "<<g.size()*f.size()
            <<" long "<<final_tests<<" triangles "<<tris<<" squares "<<squares<<"/"<<passed<<endl;
        return true;
    }
};
}

int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    return Linked(f).verify()?0:1;
}
