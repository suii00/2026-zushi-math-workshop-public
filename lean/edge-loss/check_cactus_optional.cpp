// See CactusOptional.md. All cycle lengths with an avoidable apex.
#define CHECK_CACTUS_FOUR_MARKS
#include "check_cactus_four_marks.cpp"
#include "cactus_panel.hpp"

namespace {
struct Wide: Four {
    const int n;
    using Letters=set<Row>;
    array<Letters,5> pending;
    Letters mixed;
    set<int> exceptional;
    map<array<int,4>,Panel> panels;
    size_t tried=0,raw=0,open=0,combined=0;

    explicit Wide(const Family &a):Four(a),n(a.size()) {}

    const Profile &at(int x) const {return f[x/2];}
    int loss(int x) const {return x%2?0:at(x).t;}

    // Two internal vertices a,b, in that order starting at v. Cut a-b,
    // the edge after b, or the first edge on the other arc.
    Profile forward(const Profile &v,int a,int b) const {
        int d=a%2?v.t:0;
        auto r=M(at(b),M(at(a),lift_B(v,d)));
        if (bare(at(a))) {
            auto u=M(at(b),M(at(a),single_fee(v,d)));
            r=max_v(r,drop_full(u),r.t);
        }
        return r;
    }
    void two() {
        vector<vector<int>> pass(2*n,vector<int>(2*n));
        for (int h=0;h<static_cast<int>(tops.size());h++) {
            const auto &v=tops[h];
            for (int i=0;i<n;i++) for (int y=0;y<=f[i].t;y++) {
                int a=2*i+y;
                auto s=M(v,lift_B(f[i],loss(a))),t=M(f[i],lift_B(v,y?v.t:0));
                if (covered(s)||covered(t)) continue;
                ++raw;
                bool both=covered(v)&&covered(M(v,f[i]));
                for (int j=0;j<n;j++) for (int x=0;x<=f[j].t&&!(x&&y);x++) {
                    int b=2*j+x;
                    auto l=arm({a,b},2,v,loss(b));
                    if (covered(l)) continue;
                    auto r=forward(v,a,b);
                    if (covered(r)) continue;
                    if (both) {
                        auto &ok=pass[a][b];
                        if (!ok) ok=all_of(f.begin(),f.end(),[&](const Profile &p) {
                            return ordinary({b,a},p)&&strong_arm({b,a},p);
                        })?1:-1;
                        if (ok==1) continue;
                    }
                    if (admit(l)||admit(r)||admit(s)||admit(t)) continue;
                    pending[2].insert({h,a,b});
                }
            }
        }
    }

    // Extend the long arc to length k in internal vertices. At k=3
    // also test one internal vertex on the other arc instead.
    bool longer(int k) {
        for (const auto &row:pending[k-1]) {
            int h=row[0],a=row[1],b=row[2];
            const auto &v=tops[h];
            Row u(row.begin()+1,row.end());
            auto r=forward(v,a,b);
            for (int j=2;j<k-1;j++) r=M(at(u[j]),r);
            auto s=M(v,lift_B(at(a),loss(a))),t=M(at(a),lift_B(v,a%2?v.t:0));
            auto l=arm({a,b},2,v,loss(b));
            if (k==3&&(covered(s)||covered(t)||covered(l)||covered(r))) continue;
            for (int i=0;i<n;i++) for (int y=0;y<=f[i].t;y++) {
                int z=2*i+y;
                if (!(y&&row.back()%2)) {
                    u.push_back(z);
                    auto left=arm(u,k,v,loss(z)),right=M(f[i],r);
                    u.pop_back();
                    if (!covered(left)&&!covered(right)&&!admit(left)&&!admit(right)) {
                        if (k==5) return false;
                        Row q=row;
                        q.push_back(z);
                        pending[k].insert(q);
                    }
                }
                if (k!=3) continue;
                auto x=M(v,lift_B(f[i],loss(z))),w=M(f[i],lift_B(v,y?v.t:0));
                if (covered(x)||covered(w)) continue;
                auto p=M(f[i],l),q=M(f[i],s),d=M(at(a),x),e=M(at(b),d);
                if (covered(p)||covered(q)||covered(d)||covered(e)) continue;
                if (admit(p)||admit(q)||admit(d)||admit(e)||admit(x)||admit(w)) continue;
                mixed.insert({h,a,b,z});
            }
        }
        return true;
    }

    // The complete internal lists are now short. Cut after a vertex
    // of l, charge there and return via r. Or cut at v, charging v.
    bool cut(const Profile &v,const Row &l,const Row &r) {
        auto take=[&](Profile x) {
            if (admit(x)) return true;
            for (int i:r) {
                x=M(at(i),x);
                if (admit(x)) return true;
            }
            return false;
        };
        for (int k=static_cast<int>(l.size());k>=1;k--)
            for (int d=loss(l[k-1]);d>=0;d--)
                if (take(arm(l,k,v,d))) return true;
        if (!r.empty()) for (int d=r[0]%2?v.t:0;d>=0;d--)
            if (take(lift_B(v,d))) return true;
        return false;
    }
    const Panel &panel(int len,int i,int j,int k=-1) {
        return panels.try_emplace({len,i,j,k},len,i,j,k).first->second;
    }
    Profile fifth(const Profile &v) {return panel(5,1,3).use(v,f[140]);}

    // Join the whole path without cutting. If the boundary bit agrees,
    // add a no-exclusion cut at either endpoint.
    bool entire(int h,const Row &l,const Row &r) {
        ++tried;
        const auto &v=tops[h];
        if (cut(v,l,r)||cut(v,r,l)) return true;
        ++open;
        Row line(r.rbegin(),r.rend());
        line.push_back(-1);
        line.insert(line.end(),l.begin(),l.end());
        int len=line.size();
        if (len>6) return false;
        auto node=[&](int i)->const Profile &{return line[i]<0?v:at(line[i]);};
        Row index;
        for (int i=0;i<len;i++) if (line[i]==-1||!bare(node(i))) index.push_back(i);
        if (index.size()==1) index.push_back(len-1);
        if (index.size()>3) return false;
        int i=index[0],j=index[1],k=index.size()==2?-1:index[2];
        auto w=panel(len,i,j,k).use(node(i),node(j),k<0?nullptr:&node(k));
        if (admit(w)) return true;
        for (int d:{1,-1}) {
            int a=d>0?0:len-1;
            auto y=lift_B(node(a),0);
            for (int t=a+d;0<=t&&t<len;t+=d) y=M(node(t),y);
            if (w.t==y.t) w=max_v(w,y,w.t);
        }
        if (admit(w)) return true;
        if (line!=Row{1,-1,1,280,1}||v.t||!covers(source,fifth(v))) return false;
        exceptional.insert(h);
        return true;
    }

    bool large() {
        for (auto &b:pending) b.clear();
        mixed.clear();
        exceptional.clear();
        raw=tried=open=0;
        two();
        for (int k=3;k<=5;k++) if (!longer(k)) return false;
        for (int m=2;m<=4;m++) for (int j=0;j<=m;j++) if (m+j>=3) {
            for (auto &x:pending[m]) {
                int h=x[0],a=x[1],b=x[2];
                Row l(x.begin()+1,x.end());
                if (!j) {
                    if (!entire(h,l,{})) return false;
                } else if (j==1) {
                    for (auto &y:mixed) if (y[0]==h&&y[1]==a&&y[2]==b)
                        if (!entire(h,l,{y[3]})) return false;
                } else {
                    for (auto &y:pending[j]) {
                        if (y[0]!=h||!mixed.contains({h,a,b,y[1]})||
                            !mixed.contains({h,y[1],y[2],a})) continue;
                        if (!entire(h,l,Row(y.begin()+1,y.end()))) return false;
                    }
                }
            }
        }
        cout<<"cycles "<<raw<<" lengths "<<pending[2].size()<<"/"<<pending[3].size()
            <<"/"<<pending[4].size()<<" mixed "<<mixed.size()<<" paths "<<tried
            <<" open "<<open<<" exceptions "<<exceptional.size()<<endl;
        return true;
    }

    // Insert the fifth case into the two-schedule induction of
    // CactusFourMarks. For a given right input use its source
    // representative before taking the representative at the exit.
    bool paths() {
        if (!remaining()) return false;
        size_t extra=0;
        for (int j=0;j<static_cast<int>(source.size());j++) for (int i=0;i<n;i++) {
            auto v=M(f[i],source[j]);
            int h=id(tops,v);
            if (h<0) return false;
            if (!exceptional.contains(h)||covered(fifth(v))) continue;
            if (i!=0) return false;
            possible[j].emplace_back(i,5);
            ++extra;
        }
        vector<pair<Profile,Profile>> five;
        auto step=[&](const Profile &z,const Profile *a,bool mark) {
            int j=id(source,z);
            if (j<0) return false;
            for (auto [i,k]:possible[j]) {
                auto v=M(f[i],z),h=a?M(f[i],*a):f[i];
                if (!k) {
                    if (!include(h,v,mark)) return false;
                } else if (k<5) {
                    if (!include(edge(k,h),edge(k,v),true)) return false;
                } else if (!covered(fifth(v))) {
                    if (!a||!include(fifth(h),fifth(v),true)) return false;
                    five.emplace_back(h,v);
                }
            }
            return true;
        };
        for (const auto &z:seed) if (!step(z,nullptr,false)) return false;
        for (size_t i=0;i<arms.size();i++) {
            auto a=arms[i];
            if (a.a.t!=a.z.t||!step(a.z,&a.a,marked[i])) return false;
        }
        // On a three-mark hexagon, failure in both directions forces
        // the two exceptional exits and three intervening singletons.
        combined=0;
        for (auto &p:five) for (auto &q:five) {
            if (!admit(panel(5,1,3).use(p.second,q.first))) return false;
            ++combined;
        }
        if (!three()||!junctions()) return false;
        cout<<"fifth "<<extra<<" joined "<<combined<<" arms "<<arms.size()
            <<" active "<<active.size()<<" exits "<<exits.size()<<endl;
        return true;
    }

    bool verify() {
        pair_rules();
        if (n!=487||!bare(f[0])||f[1].t||f[140].t||!f[311].t) return false;
        if (!ordinary_proof.verify()||!prepare()) return false;
        prepare_coarse();
        if (!explore()) return false;
        declined.clear();
        veto();
        Profile p;
        p.v={-1000,-1000,0,0,0,-5,0,0,0,0,0,0,0,-5,0,0,0,-5,0,0,0,0,0,0,
             0,-5,0,0,-5,-5,0,-5,0,-5,-5,0,-5,-5,-5,-5};
        declined.push_back(p);
        if (!large()||!paths()||!exit_tests(exits)||!short_trials(exits)) return false;
        for (const auto &q:loaded(g)) add_ac(deep,q);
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
            for (const auto &q:loaded(added)) add_ac(deep,q);
        }

        // Recheck all implications with the families fixed.
        generating=false;
        rescued=trials=final_tests=tris=squares=passed=0;
        for (const auto &q:f) if (!covers(g,q)||!covers(deep,q)) return false;
        for (const auto &q:g) for (const auto &a:f) {
            auto w=M(a,q);
            if (!good(w)||!covers(g,w)||!covers(deep,w)) return false;
        }
        if (!check_source()||!large()||!paths()) return false;
        Family output=exits;
        for (const auto &a:f) if (!bare(a)) output.push_back(a);
        if (!exit_tests(output)||!short_trials(exits)||!short_trials(deep)||!bridge_tests(g))
            return false;
        cout<<"right "<<g.size()<<" upper "<<deep.size()<<" parents "<<g.size()*f.size()
            <<" long "<<final_tests<<" triangles "<<tris<<" squares "<<squares<<"/"<<passed<<endl;
        return true;
    }
};
}

#ifndef CHECK_CACTUS_OPTIONAL
int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    return Wide(f).verify()?0:1;
}
#endif
