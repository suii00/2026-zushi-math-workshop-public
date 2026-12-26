// An arbitrary chain of cactus blocks leading to an optional apex.
// Includes the earlier certificates, rebuilt from scratch.
#define main check_cactus_entry_program
#include "check_cactus_entry.cpp"
#undef main
#include "cactus_route.hpp"

namespace {
// Set delta = t when excluding the cut vertex in alpha, otherwise 0.
// Reserve one move for a possible conflict; see the vacancy test below.
Profile single_fee(const Profile &p,int delta) {
    auto q=lift_B(p,delta);
    for (int j=0;j<S;j+=2) if (p.v[j]!=missing)
        q.v[j]=max(q.v[j],p.v[j]+5*(delta-1));
    for (int j=S;j<N;++j) if (p.v[j]!=missing) {
        auto [a,b]=slots[j-S];
        q.v[j]=max(q.v[j],p.v[j]+5*(2*delta-2+(a%2)+(b%2)));
    }
    q.normalize();
    return q;
}

struct Routing {
    const Entries &e;
    const Family &f;
    Cycles c;
    Family extra;
    vector<pair<Row,int>> hard;
    size_t unresolved=0,final_tests=0;

    explicit Routing(const Entries &entry):e(entry),f(entry.f),c(f,f) {}

    // Start at u[k-1], attach towards u[0], then attach at p.
    // Charge the initial vertex. With a bare neighbor and the next
    // vertex vacant, a single reserved move suffices.
    Profile arm(const Row &u,int k,const Profile &p,int delta) const {
        auto v=lift_B(c.at(u[k-1]),delta);
        auto w=single_fee(c.at(u[k-1]),delta);
        bool bare=k>=2 && c.at(u[k-2]).v[0]!=missing;
        for (int j=k-2;j>=-1;--j) {
            const auto &q=j<0?p:c.at(u[j]);
            v=merge_at_root(q,v);
            if (bare && j>=k-3) {
                w=merge_at_root(q,w);
                if (j==k-3) v=max_v(v,drop_full(w),v.t);
            }
        }
        return v;
    }

    bool ordinary(const Row &u,const Profile &p) const {
        for (int k=2;k>0;--k) {
            int delta=u[k-1]%2?0:c.at(u[k-1]).t;
            for (int d=delta;d>=0;--d) if (covers(f,arm(u,k,p,d))) return true;
        }
        return false;
    }

    bool prepare() {
        auto rows=c.pairs();
        for (const auto &p:c.attachable) for (const auto &q:f)
            if (!covers(f,merge_at_root(q,p))) return false;
        unresolved=rows.size();
        for (auto u:rows) {
            if (all_of(f.begin(),f.end(),[&](const auto &p){return ordinary(u,p);}))
                continue;
            reverse(u.begin(),u.end());
            for (int i=0;i<static_cast<int>(f.size());++i)
                if (!ordinary(u,f[i])) hard.emplace_back(u,i);
        }
        return true;
    }

    // q is reached after a final ordinary attachment. In addition to
    // continued propagation we need the root tests of CactusEntry.
    bool end_tests(const Profile &q) const {
        bool in_all=covers(e.all,q),in_deep=covers(e.deep,q);
        if (in_all && in_deep) return true;
        for (const auto &b:f) {
            auto w=merge_at_root(b,q);
            if (!in_deep && !Entries::root_repair(w)) return false;
            if (!in_all) {
                if ((b.v[0]==missing || !w.t) && !good(w)) return false;
                if (w.t) for (const auto &a:e.seed)
                    if (!good(merge_at_root(w,a))) return false;
            }
        }
        return true;
    }

    bool covered(const Profile &p) const { return covers(e.all,p)||covers(extra,p); }

    // Bounded recursion for finding a small family. The proof uses only
    // the final checks at fixed extra, without a depth restriction.
    bool insert(const Profile &z,int depth=2) {
        if (covered(z)) return true;
        for (const auto &p:f) {
            auto q=merge_at_root(p,z);
            if (!end_tests(q)) return false;
            if (!covered(q) && (!depth || !insert(q,depth-1))) return false;
        }
        add_ac(extra,z);
        return true;
    }

    // The row is read starting at the end closest to the contact.
    // With fixed cut and fixed delta, the two attachment orders give
    // the same alpha and root bit. Take their slotwise maximum.
    bool bridge_tests(const Family &right,bool search) {
        for (const auto &[u,i]:hard) {
            array<Profile,2> branch;
            for (int k=2;k>0;--k)
                branch[k-1]=arm(u,k,f[i],u[k-1]%2?0:c.at(u[k-1]).t);
            for (const auto &z:right) {
                if (!search) ++final_tests;
                auto parent=merge_at_root(f[i],z);
                array<Profile,2> options;
                bool ok=false;
                for (int k=2;k>0;--k) {
                    auto left=merge_at_root(branch[k-1],z);
                    if (covered(left)) { ok=true; break; }
                    auto alt=arm(u,k,parent,u[k-1]%2?0:c.at(u[k-1]).t);
                    if (left.t!=alt.t) return false;
                    auto best=max_v(left,alt,left.t);
                    if (covered(best)) { ok=true; break; }
                    options[k-1]=best;
                }
                if (ok) continue;
                // Cut at the exit on the *opposite* arc and traverse
                // the two given vertices instead. When the first is
                // selected, the exit can be excluded in alpha.
                int d=u[0]%2?parent.t:0;
                auto r=lift_B(parent,d),s=single_fee(parent,d);
                for (int j=0;j<2;++j) {
                    r=merge_at_root(c.at(u[j]),r);
                    if (c.at(u[0]).v[0]!=missing) {
                        s=merge_at_root(c.at(u[j]),s);
                        if (j==1) r=max_v(r,drop_full(s),r.t);
                    }
                }
                ok=covered(r);
                if (!ok && f[i].v[0]!=missing) {
                    // A singleton exit permits simultaneous synchronization.
                    static const OneVertex hub(false);
                    for (int k=1;k<=2;++k) {
                        auto h=c.at(u[k-1]);
                        auto a=lift_B(h,u[k-1]%2?0:h.t);
                        if (k==2) a=merge_at_root(c.at(u[0]),a);
                        auto b=hub.use(a,z);
                        if (b.t!=options[k-1].t) return false;
                        options[k-1]=max_v(options[k-1],b,b.t);
                        if (covered(options[k-1])) { ok=true; break; }
                    }
                }
                if (!ok && search) for (int depth:{2,4}) {
                    for (int k=2;k>0;--k)
                        if (insert(options[k-1],depth)) { ok=true; break; }
                    if (ok || insert(r,depth)) { ok=true; break; }
                }
                if (!ok) return false;
            }
        }
        return true;
    }

    size_t tris=0,squares=0,passed=0;
    bool short_trials(const Family &g,bool search) {
        static const OneVertex half(true);
        static const Corners corners;
        static const Twin twin;
        for (const auto &q:g) {
            vector<pair<int,Profile>> unresolved_pairs;
            for (int i=0;i<static_cast<int>(f.size());++i) {
                auto z=both(f[i],q);
                if (!search) ++tris;
                if (!covered(z) && (!search || !insert(z,4))) return false;
                auto u=merge_at_root(q,lift_B(f[i],0));
                if (!covered(u)) unresolved_pairs.emplace_back(i,u);
            }
            // If one charged arm attached to q is already covered, the
            // other arm uses the verified ordinary propagation rule.
            if (!search) passed+=f.size()*(f.size()+1)/2;
            for (const auto &[i,r]:unresolved_pairs) for (const auto &[j,t]:unresolved_pairs) if (i<=j) {
                if (!search) ++squares;
                auto x=merge_at_root(f[i],t);
                if (covered(x)) continue;
                auto y=merge_at_root(f[j],r);
                if (covered(y)) continue;
                if (x.t==y.t) {
                    x=y=max_v(x,y,x.t);
                    if (covered(x)) continue;
                }
                auto z=f[i].v[0]!=missing ? half.use(q,f[j]) : corners.use(f[i],f[j],q);
                if (f[i].v[0]!=missing && f[j].v[0]!=missing) z=max_v(z,twin(q),z.t);
                if (z.t==x.t) z=max_v(z,x,z.t);
                if (z.t==y.t) z=max_v(z,y,z.t);
                if (covered(z)) continue;
                if (search && (insert(z,2)||insert(x,2)||insert(y,2)||insert(z,4))) continue;
                return false;
            }
        }
        return true;
    }

    Family loaded(const Family &g) const {
        Family out;
        for (const auto &p:f) for (const auto &z:g) {
            auto q=merge_at_root(p,z);
            if (!covers(e.all,q)) add_ac(out,q);
        }
        return out;
    }

    bool verify() {
        pair_rules();
        if (!prepare() || !short_trials(e.all,true)) return false;
        if (!bridge_tests(e.seed,true) || !bridge_tests(e.all,true)) return false;
        for (int stage=0;stage<8;++stage) {
            auto old=extra;
            if (!short_trials(loaded(old),true) || !bridge_tests(old,true)) return false;
            if (all_of(extra.begin(),extra.end(),[&](const auto &p){return covers(old,p);})) break;
        }
        // Check every transition against the final family, without search.
        for (const auto &z:extra) for (const auto &p:f) {
            auto q=merge_at_root(p,z);
            if (!covered(q) || !end_tests(q)) return false;
        }
        auto right=loaded(extra);
        if (!short_trials(e.all,false)||!short_trials(right,false)) return false;
        for (const auto *g:{&e.all,&e.seed,static_cast<const Family *>(&extra)})
            if (!bridge_tests(*g,false)) return false;
        cout<<"two unresolved "<<unresolved<<" hard "<<hard.size()
            <<" extra "<<extra.size()<<" propagation "<<extra.size()*f.size()
            <<" loaded "<<right.size()<<" tests "<<final_tests<<" triangles "<<tris<<" square "<<squares<<"/"<<passed<<'\n';
        return true;
    }
};
} // namespace

int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    Entries e(f);
    e.generate();
    if (!e.verify()) return 1;
    return Routing(e).verify()?0:1;
}
