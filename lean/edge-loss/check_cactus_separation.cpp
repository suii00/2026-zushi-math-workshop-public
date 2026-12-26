// A chain of triangles separating two contacts. See CactusSeparation.md.
#define CHECK_CACTUS_MEETING
#include "check_cactus_meeting.cpp"

namespace {
struct Separation: Meeting {
    Family seed,source,upper,exception,ordinary,post_active,exit_rows;
    Bundle post,all;
    vector<Family> inactive;
    OneVertex hub{false};
    size_t trans=0,branches=0,revisited=0;
    explicit Separation(const Family &a):Meeting(a) {
        for (const auto &p:f) add_ac(seed,lift_B(p,p.t));
        g=f;
        deep=f;
    }

    // At a triangle, a state outside the usual right family can
    // only come from bit zero opposite a singleton.
    bool crossing(const Profile &v) {
        for (const auto &p:f) {
            auto q=both(p,v);
            if (admit(q)) continue;
            if (v.t || !bare(p)) return false;
            if (generating) {
                add_ac(exception,q);
                add_ac(source,q);
            } else if (!covers(exception,q)) return false;
        }
        return true;
    }

    bool explore() {
        source=seed;
        Family done,pending;
        for (int k=0;k<32;++k) {
            auto todo=diff(source,done);
            if (todo.empty()) break;
            done=source;
            for (const auto &z:todo) for (const auto &p:f) {
                auto q=M(p,z);
                if (!covers(f,q)) add_ac(upper,q);
                if (!admit(q)) add_ac(source,q);
            }
            for (const auto &v:upper)
                if (!covers(pending,v)&&!crossing(v)) return false;
            pending=upper;
        }
        return true;
    }

    // After the most recent triangle, keep both the activated arm
    // and its ordinary counterpart. For the latter it suffices to
    // remember the bit of the input at the end of the triangle.
    bool pairs() {
        for (const auto &p:f) if (!p.t) add_ac(ordinary,both(p,leaf()));
        auto add=[&](Bundle &b,const Arm &a) {
            if (!covered(a.z)&&!covered_pair(b,a)) b.push_back(a);
        };
        for (const auto &r:exception) for (const auto &u:ordinary)
            add(post,{u,r,-1,{}});
        auto extend=[&](Bundle &b) {
            for (size_t i=0;i<b.size();++i) {
                auto a=b[i];
                for (const auto &p:f) add(b,extend_arm(a,p));
            }
        };
        extend(post);
        for (const auto &a:post) add_ac(post_active,a.z);
        all=post;
        for (const auto &r:seed) for (const auto &p:f) add(all,{p,M(p,r),-1,{}});
        extend(all);
        inactive.resize(source.size());
        for (const auto &a:all) {
            auto j=index(source,a.z);
            if (j==source.size()) return false;
            add_ac(inactive[j],a.a);
        }
        return true;
    }
    static size_t index(const Family &a,const Profile &p) {
        size_t i=0;
        while (i<a.size()&&!weaker(a[i],p)) ++i;
        return i;
    }

    bool check_pairs() {
        for (const auto &p:f) if (!covers(seed,lift_B(p,p.t))) return false;
        for (const auto &r:seed) if (!covers(source,r)) return false;
        for (const auto &r:source) for (const auto &p:f) {
            auto v=M(p,r);
            if (!covered(v)&&!covers(source,v)) return false;
            if (!covers(f,v)&&!covers(upper,v)) return false;
        }
        // For v in F, crossing is checked by short_trials(deep).
        for (const auto &v:upper) if (!crossing(v)) return false;
        auto accepts=[&](const Bundle &b,const Arm &a) {
            return covered(a.z)||covered_pair(b,a);
        };
        for (const auto &r:exception) {
            if (!covers(source,r)) return false;
            for (const auto &p:f) if (!p.t) {
                Arm a{both(p,leaf()),r,-1,{}};
                if (!accepts(post,a)||!accepts(all,a)) return false;
            }
        }
        for (const auto &r:seed) for (const auto &p:f)
            if (!accepts(all,{p,M(p,r),-1,{}})) return false;
        for (const auto *b:{&post,&all}) for (const auto &a:*b) {
            if (a.len!=-1||a.a.t!=a.z.t) return false;
            for (const auto &p:f) {
                ++trans;
                if (!accepts(*b,extend_arm(a,p))) return false;
            }
        }
        for (const auto &a:all) {
            auto j=index(source,a.z);
            if (j==source.size()||!covers(inactive[j],a.a)) return false;
        }
        return true;
    }

    bool pass(const Profile &p) {
        if (bare(p)) return false;
        if (!generating) return covers(f,p)||covers(exit_rows,p);
        if (!covered(p)) return false;
        // Only a search preference, as in CactusMeeting.
        if (!p.t&&p.v[2]<=3&&p.v[3]<=-3&&p.v[4]<=-2&&p.v[S+4]<0&&p.v[S+5]<0)
            return false;
        if (!covers(f,p)) add_ac(exit_rows,p);
        return true;
    }
    bool join() {
        vector<array<bool,2>> risk;
        for (const auto &z:post_active) {
            array<bool,2> flags{};
            for (const auto &p:f)
                if (!pass(M(p,z))&&!bare(p)) flags[p.t]=true;
            risk.push_back(flags);
        }
        for (const auto &arm:post) {
            const auto &a=arm.a,&z=arm.z;
            for (const auto &p:f) {
                auto t=M(p,z);
                if (pass(t)) continue;
                for (const auto &s:seed) {
                    auto v=max_v(t,M(M(p,a),s),t.t);
                    if (pass(v)) continue;
                    v=max_v(v,M(M(p,s),a),v.t);
                    if (bare(p)) v=max_v(v,hub.use(a,s),v.t);
                    if (!pass(v)) return false;
                }
            }
        }
        branches=revisited=0;
        for (const auto &arm:post) {
            const auto &a=arm.a,&z=arm.z;
            auto k=index(post_active,z);
            if (k==post_active.size()) return false;
            if (!risk[k][0]&&!risk[k][1]) continue;
            for (const auto &p:f) {
                auto o=M(p,a);
                for (size_t j=0;j<source.size();++j) {
                    const auto &q=source[j];
                    if (!risk[k][p.t*(1-q.t)]) continue;
                    auto t=M(o,q);
                    if (pass(t)) continue;
                    ++branches;
                    auto v=max_v(t,M(M(p,q),a),t.t);
                    if (bare(p)) v=max_v(v,hub.use(a,q),v.t);
                    if (pass(v)) continue;
                    for (const auto &d:inactive[j]) {
                        ++revisited;
                        if (d.t!=q.t) return false;
                        auto w=max_v(v,M(M(p,d),z),v.t);
                        if (pass(w)) continue;
                        w=max_v(w,M(M(p,z),d),v.t);
                        if (bare(p)) w=max_v(w,hub.use(z,d),v.t);
                        if (!pass(w)) return false;
                    }
                }
            }
        }
        return true;
    }

    bool verify_all() {
        pair_rules();
        if (!ordinary_proof.verify()||!prepare()) return false;
        prepare_coarse();
        if (!explore()||!pairs()||!join()) return false;
        cout<<"right inputs "<<source.size()<<" upper "<<upper.size()
            <<" exceptions "<<exception.size()<<" pairs "<<post.size()<<"/"<<all.size()
            <<" exits "<<exit_rows.size()<<endl;
        declined.clear();
        Profile reject;
        reject.t=1;
        reject.v={-1000,-1000,-3,-3,-3,-3,2,-1000,-8,-8,-3,-3,-8,-8,-3,-3,-8,-8,-8,-8,
                  -3,-3,2,-1000,-3,-3,-3,-3,-3,-3,-3,-1000,-3,-1000,-6,-6,-6,-11,-6,-6};
        declined.push_back(reject);
        if (!exit_tests(exit_rows)||!short_trials(exit_rows)) return false;
        for (const auto &p:loaded(g)) add_ac(deep,p);
        Family prev,prev_deep;
        for (int stage=0;stage<16;++stage) {
            auto orig=g;
            auto right=diff(g,prev),tops=diff(deep,prev_deep);
            if (right.empty()) break;
            if (!short_trials(tops)||!bridge_tests(right)) return false;
            prev=std::move(orig);
            prev_deep=deep;
            auto added=diff(g,prev);
            if (added.empty()) break;
            for (const auto &p:loaded(added)) add_ac(deep,p);
        }
        // Recheck everything on the frozen families.
        generating=false;
        rescued=trials=final_tests=tris=squares=passed=0;
        for (const auto &p:f) if (!covers(g,p)||!covers(deep,p)) return false;
        for (const auto &q:g) for (const auto &p:f) {
            auto w=M(p,q);
            if (!good(w)||!covers(g,w)||!covers(deep,w)) return false;
        }
        Family exits=exit_rows;
        for (const auto &p:f) if (!bare(p)) exits.push_back(p);
        if (!check_pairs()||!join()||!exit_tests(exits)||!short_trials(exit_rows)) return false;
        cout<<"pair transitions "<<trans<<" branches "<<branches<<" revisited "<<revisited<<endl;
        if (!short_trials(deep)||!bridge_tests(g)) return false;
        cout<<"right "<<g.size()<<" upper "<<deep.size()<<" parents "<<g.size()*f.size()
            <<" long "<<final_tests<<" triangles "<<tris<<" squares "<<squares<<"/"<<passed<<endl;
        return true;
    }
};
}

int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    return Separation(f).verify_all()?0:1;
}
