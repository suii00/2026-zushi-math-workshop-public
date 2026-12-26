// Two contacts separated by triangles and squares. See CactusFourMarks.md.
#define CHECK_CACTUS_MEETING
#include "check_cactus_meeting.cpp"
#include "cactus_three_marks.hpp"

namespace {
struct Four: Meeting {
    Family seed,source,tops;
    Family triangles,opposite,adjacent;
    OneVertex half{true},hub{false};
    Corners corners;
    Twin twin;

    explicit Four(const Family &a):Meeting(a) {
        g=f;
        deep=f;
        for (const auto &p:f) add_ac(seed,lift_B(p,p.t));
    }
    static int id(const Family &b,const Profile &p) {
        for (int i=0;i<static_cast<int>(b.size());++i)
            if (weaker(b[i],p)) return i;
        return -1;
    }
    static void combine(Profile &a,const Profile &x,const Profile &y) {
        if (x.t==a.t) a=max_v(a,x,a.t);
        if (y.t==a.t) a=max_v(a,y,a.t);
    }
    bool unresolved(Family &b,const Profile &p) {
        if (generating) add_ac(b,p);
        return generating||covers(source,p);
    }

    // At the far end of the next cycle q has a single output vertex.
    // Only the four shapes specified in edge() may fail to reach G.
    bool blocks(const Family &rows) {
        const int n=static_cast<int>(f.size());
        for (const auto &q:rows) {
            for (const auto &p:f) {
                auto z=both(p,q);
                if (!admit(z)&&(!bare(p)||q.t||!unresolved(triangles,z))) return false;
            }
            vector<pair<int,Profile>> open;
            for (int i=0;i<n;++i) {
                auto z=M(q,lift_B(f[i],0));
                if (!covered(z)) open.emplace_back(i,z);
            }
            // Opposite marks; cut one of the entrance edges, or keep both.
            for (const auto &[i,x]:open) for (const auto &[j,y]:open) if (i<=j) {
                auto r=M(f[j],x),s=M(f[i],y);
                if (covered(r)||covered(s)) continue;
                if (r.t==s.t) r=s=max_v(r,s,r.t);
                if (covered(r)) continue;
                auto z=i?corners.use(f[i],f[j],q):half.use(q,f[j]);
                if (!j) z=max_v(z,twin(q),z.t);
                combine(z,r,s);
                if (admit(z)||admit(r)||admit(s)) continue;
                if (q.t||i||(j&&j!=311)||!unresolved(opposite,z)) return false;
            }
            // Adjacent marks; the longer arc reads q,i,j,entrance.
            for (const auto &[i,x]:open) {
                auto y=M(f[i],lift_B(q,0));
                if (covered(y)) continue;
                for (int j=0;j<n;++j) {
                    auto r=arm({2*i,2*j},2,q,0),s=M(f[j],y);
                    if (covered(r)||covered(s)) continue;
                    if (!i) s=max_v(s,drop_full(M(f[j],M(f[0],single_fee(q,0)))),s.t);
                    auto z=corners.use(q,f[j],f[i]);
                    if (r.t==s.t) r=s=max_v(r,s,r.t);
                    combine(z,r,s);
                    if (admit(z)||admit(r)||admit(s)||admit(x)||admit(y)) continue;
                    if (!q.t||i!=1||j||!unresolved(adjacent,z)) return false;
                }
            }
        }
        return true;
    }

    void veto() {
        // Only for generation, never used in the proof checks.
        Profile p;
        p.t=1;
        p.v={-1000,-1000,-3,-3,-3,-3,2,-1000,-8,-8,-3,-3,-8,-8,-3,-3,-8,-8,-8,-8,
              -3,-3,2,-1000,-3,-3,-3,-3,-3,-3,-3,-1000,-3,-1000,-6,-6,-6,-11,-6,-6};
        declined.push_back(p);
    }
    bool explore() {
        veto();
        source=seed;
        Family prior,done;
        for (int stage=0;stage<40;++stage) {
            auto new_rows=diff(tops,prior);
            prior=tops;
            if (!blocks(new_rows)) return false;
            for (const auto *b:{&opposite,&adjacent,&triangles})
                for (const auto &p:*b) add_ac(source,p);
            auto todo=diff(source,done);
            done=source;
            if (todo.empty()) break;
            for (const auto &z:todo) for (const auto &p:f) {
                auto v=M(p,z);
                if (!admit(v)) add_ac(source,v);
                add_ac(tops,v);
            }
        }
        cout<<"source "<<source.size()<<" tops "<<tops.size()<<" exceptions "
            <<triangles.size()<<"/"<<opposite.size()<<"/"<<adjacent.size()<<endl;
        return true;
    }
    bool check_source() {
        for (const auto &p:f) if (!covers(seed,lift_B(p,p.t))) return false;
        for (const auto &z:seed) if (!covers(source,z)) return false;
        for (const auto &z:source) for (const auto &p:f) {
            auto v=M(p,z);
            if (!covered(v)&&!covers(source,v)) return false;
            if (!covers(tops,v)) return false;
        }
        return blocks(tops);
    }

    // k=1 triangle, k=2,3 opposite, k=4 adjacent. The returned table
    // uses the exact uncut benchmark and the same boundary bit.
    Profile edge(int k,const Profile &q) const {
        if (k==1) return both(f[0],q);
        if (k==4) {
            auto r=arm({2,0},2,q,0),s=M(f[0],M(f[1],lift_B(q,0)));
            auto z=corners.use(q,f[0],f[1]);
            combine(z,r,s);
            return z;
        }
        int j=k==2?0:311;
        auto z=half.use(q,f[j]);
        if (!j) z=max_v(z,twin(q),z.t);
        combine(z,M(f[0],M(q,lift_B(f[j],0))),M(f[j],M(q,lift_B(f[0],0))));
        return z;
    }
    vector<vector<pair<int,int>>> possible;
    bool remaining() {
        possible.assign(source.size(),{});
        array<int,5> count{};
        for (size_t j=0;j<source.size();++j) for (int i=0;i<static_cast<int>(f.size());++i) {
            auto v=M(f[i],source[j]);
            auto append=[&](int k){possible[j].emplace_back(i,k);++count[k];};
            if (!covered(v)) append(0);
            for (int k=1;k<=4;++k) if (v.t==(k==4)) {
                if (k==4&&(covered(M(v,lift_B(f[1],0)))||covered(M(f[1],lift_B(v,0)))))
                    continue;
                if (covered(edge(k,v))) continue;
                if (k==4&&(!bare(f[i])||!bare(source[j]))) return false;
                append(k);
            }
        }
        if (!generating) {
            cout<<"remaining";
            for (int n:count) cout<<" "<<n;
            cout<<endl;
        }
        return true;
    }
    Bundle arms;
    vector<bool> marked;
    Family active;
    bool include(const Profile &a,const Profile &z,bool mark) {
        if (a.t!=z.t) return false;
        if (covered(z)) return true;
        if (id(source,z)<0) return false;
        for (size_t i=0;i<arms.size();++i)
            if ((!mark||marked[i])&&weaker(arms[i].z,z)&&weaker(arms[i].a,a)) return true;
        if (!generating) return false;
        arms.push_back({a,z,-1,{}});
        marked.push_back(mark);
        add_ac(active,z);
        return true;
    }
    bool track() {
        auto step=[&](const Profile &z,const Profile *a,bool mark) {
            int j=id(source,z);
            if (j<0) return false;
            for (auto [i,k]:possible[j]) {
                auto v=M(f[i],z),h=a?M(f[i],*a):f[i];
                if (!k) {
                    if (!include(h,v,mark)) return false;
                } else if (!include(edge(k,h),edge(k,v),true)) return false;
            }
            return true;
        };
        for (const auto &z:seed) if (!step(z,nullptr,false)) return false;
        for (size_t i=0;i<arms.size();++i) {
            auto a=arms[i];
            if (a.a.t!=a.z.t||!step(a.z,&a.a,marked[i])) return false;
        }
        return true;
    }

    // With three marks the only way the adjacent orientation can fail
    // is a bare contact with a bare apex. If the other orientation is
    // opposite, try both schedules and then the all-bare five-point case.
    bool three() const {
        if (!covered(Ring()(f[1]))) return false;
        if (!covers(seed,lift_B(leaf(),1))) return false;
        auto v=M(leaf(),lift_B(leaf(),1));
        auto direct=five_marks();
        size_t checks=0,final=0;
        auto test=[&](const Profile &z,const Profile *a) {
            int j=id(source,z);
            if (j<0) return false;
            for (auto [h,k]:possible[j]) if (k==2) {
                auto w=edge(2,M(f[h],z));
                if (covered(w)) continue;
                ++checks;
                auto b=a?M(f[h],*a):f[h];
                auto x=corners.use(v,leaf(),b);
                combine(x,M(v,M(b,lift_B(leaf(),0))),M(leaf(),M(b,lift_B(v,0))));
                if (x.t!=w.t) return false;
                if (covered(max_v(x,w,x.t))) continue;
                ++final;
                if (!a||!bare(*a)||!bare(f[h])||!covered(direct)) return false;
            }
            return true;
        };
        if (!test(lift_B(leaf(),1),nullptr)) return false;
        for (const auto &a:arms)
            if (bare(a.z)||!test(a.z,&a.a)) return false;
        if (!generating) cout<<"three marks "<<checks<<" five points "<<final<<endl;
        return true;
    }

    Family exits;
    bool pass(const Profile &v,bool last=false) {
        if (bare(v)) return false;
        if (covers(f,v)||covers(exits,v)) return true;
        if (!generating) return false;
        if (!last&&!v.t&&v.v[2]==missing&&v.v[S+5]<=-2&&v.v[S+4]<=3) return false;
        if (!last&&!v.t&&v.v[2]<=3&&v.v[3]<=0&&v.v[S+4]<=1&&v.v[S+5]<=1) return false;
        if (!covered(v)) return false;
        add_ac(exits,v);
        return true;
    }
    bool junctions() {
        const size_t n=f.size(),m=arms.size(),r=active.size();
        vector<vector<bool>> bad(n,vector<bool>(r));
        vector<array<bool,2>> risk(r);
        for (size_t h=0;h<n;++h) for (size_t j=0;j<r;++j) {
            bad[h][j]=!pass(M(f[h],active[j]));
            if (!bare(f[h])&&bad[h][j]) risk[j][f[h].t]=true;
        }
        vector<int> index;
        for (const auto &a:arms) {
            int j=id(active,a.z);
            if (j<0) return false;
            index.push_back(j);
        }
        size_t pairs=0,full=0;
        for (size_t h=0;h<n;++h) {
            const auto &p=f[h];
            Family a(m),z(m);
            vector<int> ord(m);
            for (size_t i=0;i<m;++i) {
                a[i]=M(p,arms[i].a);
                z[i]=M(p,arms[i].z);
                ord[i]=id(f,a[i]);
                if (!marked[i]||!bad[h][index[i]]||pass(z[i])) continue;
                for (const auto &s:seed) {
                    auto v=max_v(z[i],M(a[i],s),z[i].t);
                    if (pass(v)) continue;
                    v=max_v(v,M(M(p,s),arms[i].a),v.t);
                    if (bare(p)) v=max_v(v,hub.use(arms[i].a,s),v.t);
                    if (!pass(v,true)) return false;
                }
            }
            for (size_t i=0;i<m;++i) if (marked[i]) for (size_t j=0;j<m;++j) {
                if (ord[i]>=0&&!bad[ord[i]][index[j]]) continue;
                if (ord[j]>=0&&!bad[ord[j]][index[i]]) continue;
                if (!risk[index[i]][a[j].t]||!risk[index[j]][a[i].t]) continue;
                ++pairs;
                auto v=M(a[i],arms[j].z);
                if (pass(v)) continue;
                auto y=M(a[j],arms[i].z);
                if (pass(y)) continue;
                ++full;
                v=max_v(v,y,v.t);
                if (pass(v)) continue;
                v=max_v(v,M(z[i],arms[j].a),v.t);
                if (pass(v)) continue;
                v=max_v(v,M(z[j],arms[i].a),v.t);
                if (pass(v)) continue;
                if (bare(p)) {
                    v=max_v(v,hub.use(arms[i].z,arms[j].a),v.t);
                    v=max_v(v,hub.use(arms[i].a,arms[j].z),v.t);
                }
                if (!pass(v,true)) return false;
            }
        }
        if (!generating) cout<<"pairs "<<pairs<<" full "<<full<<endl;
        return true;
    }

    bool verify_all() {
        pair_rules();
        if (f.size()!=487||!bare(f[0])||f[1].t||!f[311].t) return false;
        if (!ordinary_proof.verify()||!prepare()) return false;
        prepare_coarse();
        if (!explore()||!remaining()||!track()||!three()||!junctions()) return false;
        cout<<"arms "<<arms.size()<<" marked "<<count(marked.begin(),marked.end(),true)
            <<" active "<<active.size()<<" exits "<<exits.size()<<endl;
        declined.clear();
        veto();
        if (!exit_tests(exits)||!short_trials(exits)) return false;
        for (const auto &p:loaded(g)) add_ac(deep,p);
        Family prev,prev_deep;
        for (int stage=0;stage<16;++stage) {
            auto orig=g;
            auto right=diff(g,prev),fresh=diff(deep,prev_deep);
            if (right.empty()) break;
            if (!short_trials(fresh)||!bridge_tests(right)) return false;
            prev=std::move(orig);
            prev_deep=deep;
            auto added=diff(g,prev);
            if (added.empty()) break;
            for (const auto &p:loaded(added)) add_ac(deep,p);
        }

        generating=false;
        rescued=trials=final_tests=tris=squares=passed=0;
        for (const auto &p:f) if (!covers(g,p)||!covers(deep,p)) return false;
        for (const auto &q:g) for (const auto &p:f) {
            auto w=M(p,q);
            if (!good(w)||!covers(g,w)||!covers(deep,w)) return false;
        }
        Family output=exits;
        for (const auto &p:f) if (!bare(p)) output.push_back(p);
        if (!check_source()||!remaining()||!track()||!three()||!junctions()) return false;
        if (!exit_tests(output)||!short_trials(exits)||!short_trials(deep)||!bridge_tests(g))
            return false;
        cout<<"right "<<g.size()<<" upper "<<deep.size()<<" parents "<<g.size()*f.size()
            <<" long "<<final_tests<<" triangles "<<tris<<" squares "<<squares<<"/"<<passed<<endl;
        return true;
    }
};
}
#ifndef CHECK_CACTUS_FOUR_MARKS
int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    return Four(f).verify_all()?0:1;
}

#endif
