// A cycle that meets a junction of two bridge routes. See CactusMeeting.md.
#define CHECK_CACTUS_GRAFT
#include "check_cactus_graft.cpp"

namespace {
// Keep the same right family as in CactusFork on the two arms. At
// the junction use a stronger target for the combined output.
struct Junction {
    Fork fork;
    Family e;
    bool generating=true;
    explicit Junction(const Fork &old):fork(old.f) {
        fork.g=old.g;
        fork.searching=false;
    }
    bool safe(const Profile &p) {
        if (bare(p)) return false;
        if (covers(fork.f,p)) return true;
        if (!generating) return covers(e,p);
        if (!fork.safe(p)) return false;
        // Search heuristic only. Avoid accepting too weak a profile
        // before trying the other schedules for the same junction.
        if (!p.t && p.v[2]==missing && p.v[S+5]<=-2 && p.v[S+4]<=3) return false;
        if (!p.t && p.v[2]<=3 && p.v[3]<=-3 && p.v[4]<=-2 && p.v[S+5]<0 && p.v[S+4]<0)
            return false;
        add_ac(e,p);
        return true;
    }
    bool admit(const Profile &p) {return safe(p);}

    bool verify() {
        for (const auto &p:fork.s) fork.arms.push_back(fork.candidates(p,true));
        for (size_t i=0;i<fork.s.size();++i) if (!fork.solve(i,*this,true)) return false;
        generating=false;
        fork.ancestors=fork.siblings=fork.ambiguous=fork.arches=0;
        size_t total=0;
        for (size_t i=0;i<fork.s.size();++i) {
            const auto &b=fork.arms[i];
            total+=b.size();
            auto check=[&](const Arm &a){return fork.safe(a.z)||covered_pair(b,a);};
            for (const auto &p:fork.f) {
                if (!check({p,M(p,fork.s[i]),0,p})) return false;
                for (const auto &a:b) if (!check(extend_arm(a,p,true))) return false;
            }
            if (!fork.solve(i,*this,true)) return false;
        }
        cout<<"junction "<<e.size()<<" arms "<<total<<" ancestor "<<fork.ancestors
            <<" siblings "<<fork.siblings<<" direct "<<fork.ambiguous
            <<" long "<<fork.arches<<endl;
        return true;
    }
};

struct Meeting: Routing {
    using Routing::Routing;
    size_t gaps=0,direct=0;

    // Order u,...,b,a,v at the exit v. Q includes v. No rearrangement
    // of ordinary inputs at v is available.
    bool exit_tests(const Family &e) {
        gaps=direct=0;
        int n=static_cast<int>(f.size());
        vector<vector<int>> pass(2*n,vector<int>(2*n));
        for (const auto &q:e) {
            if (!covered(q)) return false;
            for (int i=0;i<n;i++) for (int y=0;y<=f[i].t;y++) {
                auto a=f[i];
                auto v=M(q,lift_B(a,y?0:a.t)),u=M(a,lift_B(q,y?q.t:0));
                if (covered(v)||covered(u)) continue;
                ++gaps;
                // If only b is sent towards the entrance then a
                // remains an ordinary child at the unsplit exit.
                bool remnant=covered(M(q,a));
                for (int j=0;j<n;j++) for (int x=0;x<=f[j].t && !(y&&x);x++) {
                    int ai=2*i+y,bj=2*j+x;
                    const Row row{bj,ai};
                    auto left=arm({ai,bj},2,q,x?0:f[j].t);
                    auto right=M(f[j],u);
                    if (bare(a)) {
                        auto z=M(f[j],M(a,single_fee(q,y?q.t:0)));
                        right=max_v(right,drop_full(z),right.t);
                    }
                    if (covered(left)||covered(right)) continue;
                    auto &ok=pass[ai][bj];
                    if (!ok) ok=all_of(f.begin(),f.end(),[&](const auto &p){
                        return ordinary(row,p)&&strong_arm(row,p);
                    })?1:-1;
                    if (ok==1 && remnant) continue;
                    ++direct;
                    if (!admit(left)&&!admit(right)&&!admit(v)&&!admit(u)) {
                       cout<<"unresolved "<<(&q-e.data())<<" "<<ai<<" "<<bj<<endl;
                       return false;
                    }
                }
            }
        }
        return true;
    }

    bool extend(const Family &extra) {
        Family exit=extra;
        for (const auto &p:f) if (!bare(p)) exit.push_back(p);
        auto prev=g,prev_deep=deep;
        generating=true;
        if (declined.size()>1) declined.resize(1);
        if (!exit_tests(exit)||!short_trials(extra)) return false;
        for (const auto &p:loaded(diff(g,prev))) add_ac(deep,p);
        for (int stage=0;stage<16;++stage) {
            auto orig=g;
            auto right=diff(g,prev),upper=diff(deep,prev_deep);
            if (right.empty()) break;
            if (!short_trials(upper)||!bridge_tests(right)) return false;
            prev=std::move(orig);
            prev_deep=deep;
            auto added=diff(g,prev);
            if (added.empty()) break;
            for (const auto &p:loaded(added)) add_ac(deep,p);
        }
        // Recheck the entire enlarged closure with generation disabled.
        generating=false;
        rescued=trials=final_tests=tris=squares=passed=0;
        for (const auto &q:g) for (const auto &p:f) {
            auto w=M(p,q);
            if (!good(w)||!covers(g,w)||!covers(deep,w)) return false;
        }
        for (const auto &p:f) if (!covers(deep,p)) return false;
        if (!exit_tests(exit)||!short_trials(extra)) return false;
        cout<<"combined exits "<<exit.size()<<" two-step "<<gaps<<" residual "<<direct<<endl;
        if (!short_trials(deep)||!bridge_tests(g)) return false;
        cout<<"meeting right "<<g.size()<<" upper "<<deep.size()<<" parents "<<g.size()*f.size()<<'\n';
        cout<<"hard "<<hard.size()<<" tests "<<final_tests<<" combined "<<trials
            <<" strips "<<rescued<<" triangles "<<tris<<" square "<<squares<<"/"<<passed<<'\n';
        return true;
    }
};
}

#ifndef CHECK_CACTUS_MEETING
int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    auto ordered=f;
    sort(ordered.begin(),ordered.end(),[](const auto &a,const auto &b) {
        return tie(a.t,a.v)<tie(b.t,b.v);
    });
    Certificate stems(ordered);
    Fork fork(f);
    if (!stems.start()||!stems.close()||!stems.verify()||!fork.verify()) return 1;
    Meeting m(f);
    Junction j(fork);
    if (!j.verify()||!m.verify(stems.extra,fork.g)||!m.extend(j.e)) return 1;
    for (const auto *b:{&f,&fork.g}) for (const auto &z:*b)
        if (!covers(m.g,z)) return 1;
}
#endif
