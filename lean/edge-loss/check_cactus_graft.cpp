// A cactus graft on a single bridge. See CactusGraft.md.
#define main original_stems_program
#include "check_cactus_stems.cpp"
#undef main
#define main original_fork_program
#include "check_cactus_fork.cpp"
#undef main
#include "cactus_ordinary.hpp"
#include "cactus_strip.hpp"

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


// The new family need not be good until its first ordinary parent.
struct Routing {
    const Family &f;
    Family g,declined,deep;
    bool generating=true;
    Cycles c;
    Ordinary ordinary_proof;
    vector<pair<Row,int>> hard;
    size_t unresolved=0,final_tests=0;
    explicit Routing(const Family &ca):f(ca),c(f,f),ordinary_proof(f) {}

    bool covered(const Profile &p) const { return covers(f,p)||covers(g,p); }

    // Only for generation. Try adjoining a whole family which closes
    // on ordinary bridges. The final checks do not call this search.
    bool rejected(const Profile &z) const {
        for (const auto &p:declined) if (weaker(z,p)) return true;
        return false;
    }
    bool admit(const Profile &z) {
        if (covered(z)) return true;
        if (!generating||rejected(z)) return false;
        Family cur{z},prev;
        for (;;) {
            Family next=cur;
            for (const auto &t:cur) if (!covers(prev,t)) for (const auto &p:f) {
                auto q=M(p,t);
                if (!good(q)||rejected(q)) {
                    declined.push_back(z);
                    return false;
                }
                if (!covered(q)) add_ac(next,q);
            }
            if (all_of(next.begin(),next.end(),[&](auto &t){return covers(cur,t);})) break;
            prev=std::move(cur);
            cur=std::move(next);
        }
        for (auto &t:cur) add_ac(g,t);
        return true;
    }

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


    // Towards the entry, keep the distinguished decomposition when
    // the endpoint is the exit of the next block.
    bool strong_arm(const Row &u,const Profile &p) const {
        if (&p==&f[Ordinary::omit]) return true;
        for (int k=2;k>0;--k) {
            int delta=u[k-1]%2?0:c.at(u[k-1]).t;
            for (int d=delta;d>=0;--d) {
                auto v=arm(u,k,p,d);
                if (covers(ordinary_proof.plain,v)) return true;
                auto q=lift_B(c.at(u[k-1]),d);
                if (k==2) q=M(c.at(u[0]),q);
                if (bare(p)&&weaker(f[Ordinary::child],q)) return true;
                if (&p==&f[Ordinary::tag]) {
                    auto alt=M(arm(u,k,leaf(),d),f[Ordinary::child]);
                    if (covers(ordinary_proof.plain,max_v(v,alt,v.t))) return true;
                }
            }
        }
        return false;
    }
    bool prepare() {
        auto rows=c.pairs();
        for (const auto &p:c.attachable) if (!ordinary_proof.accepts(p)) return false;
        unresolved=rows.size();
        for (auto u:rows) {
            if (all_of(f.begin(),f.end(),[&](const auto &p){return ordinary(u,p)&&strong_arm(u,p);}))
                continue;
            reverse(u.begin(),u.end());
            for (int i=0;i<static_cast<int>(f.size());++i)
                if (i!=static_cast<int>(Ordinary::omit)&&!ordinary(u,f[i])) hard.emplace_back(u,i);
        }
        return true;
    }



    size_t rescued=0;
    Strip three{3},four{4},five{5};

    // Both internal vertices and the exit are bare. Prefer an arc
    // with more internal vertices, breaking a tie at two by choosing
    // an arc with a non-bare internal vertex if possible.
    bool rescue(const Row &u,int i,const Profile &z) {
        if (u[0]!=1||u[1]!=0||i||!z.t) return false;
        auto e=leaf(),v=M(e,z);
        auto l=M(v,M(e,lift_B(e,1)));
        auto r=M(e,M(e,lift_B(v,0)));
        auto extra=M(v,M(e,M(e,lift_B(e,0))));
        if (!admit(extra)||!admit(three(z))||!admit(four(z))||!admit(five(z))) return false;
        for (const auto &p:f) if (!bare(p))
            if (!admit(M(p,r))||!admit(M(p,l))) return false;
        ++rescued;
        return true;
    }

    // One weak representative per row. If it succeeds on a particular
    // input the actual full candidate succeeds by monotonicity.
    Family coarse;
    vector<size_t> rep;
    void prepare_coarse(){
        vector<array<Profile,2>> rows;
        for(const auto&[u,i]:hard){
           array<Profile,2> z;
           for(int k=1;k<=2;k++){
              z[k-1]=arm(u,k,f[i],u[k-1]%2?0:c.at(u[k-1]).t);
              add_ac(coarse,z[k-1]);
           }
           rows.push_back(z);
        }
        auto ok=[](const auto& q,const auto& r){return weaker(q,r[0])||weaker(q,r[1]);};
        vector<int> cnt(coarse.size());
        for(size_t k=0;k<coarse.size();k++)for(auto &r:rows)if(ok(coarse[k],r))cnt[k]++;
        for(auto &r:rows){
           size_t id=0;int best=0;
           for(size_t k=0;k<coarse.size();k++)if(cnt[k]>best&&ok(coarse[k],r)){id=k;best=cnt[k];}
           assert(best);rep.push_back(id);
        }
    }
    size_t trials=0;
    bool bridge_tests(const Family &right) {
        vector<vector<char>> skip(coarse.size());
        size_t pos=0;
        for (const auto &[u,i]:hard) {
            auto k0=rep.at(pos++);
            if (skip[k0].empty()) for (const auto& z:right)
                skip[k0].push_back(covered(M(coarse[k0],z)));
            array<Profile,2> branch;
            for (int k=2;k>0;--k)
                branch[k-1]=arm(u,k,f[i],u[k-1]%2?0:c.at(u[k-1]).t);
            if (!weaker(coarse[k0],branch[0])&&!weaker(coarse[k0],branch[1])) return false;
            for (const auto &z:right) {
                if (!generating) ++final_tests;
                if (skip[k0][&z-right.data()]) continue;
                auto v2=merge_at_root(branch[1],z);if(covered(v2))continue;
                auto v1=merge_at_root(branch[0],z);if(covered(v1))continue;
                ++trials;
                auto parent=merge_at_root(f[i],z);
                if (i==static_cast<int>(Ordinary::tag))
                    parent=max_v(parent,M(M(leaf(),z),f[Ordinary::child]),parent.t);
                array<Profile,2> options;
                bool ok=false;
                for (int k=2;k>0;--k) {
                    auto left=k==2?v2:v1;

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
                if (!ok && generating) {
                    for (int k=2;k>0;--k)
                        if (admit(options[k-1])) { ok=true; break; }
                    if (ok || admit(r)) ok=true;
                }
                if (!ok&&!rescue(u,i,z)) return false;
            }
        }
        return true;
    }

    size_t tris=0,squares=0,passed=0;
    bool short_trials(const Family &g) {
        static const OneVertex half(true);
        static const Corners corners;
        static const Twin twin;
        for (const auto &q:g) {
            vector<pair<int,Profile>> unresolved_pairs;
            for (int i=0;i<static_cast<int>(f.size());++i) {
                auto z=both(f[i],q);
                if (!generating) ++tris;
                if (!admit(z)) return false;
                auto u=merge_at_root(q,lift_B(f[i],0));
                if (!covered(u)) unresolved_pairs.emplace_back(i,u);
            }
            // If one charged arm attached to q is already covered, the
            // other arm uses the verified ordinary propagation rule.
            if (!generating) passed+=f.size()*(f.size()+1)/2;
            for (const auto &[i,r]:unresolved_pairs) for (const auto &[j,t]:unresolved_pairs) if (i<=j) {
                if (!generating) ++squares;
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
                if (!(admit(z)||admit(x)||admit(y))) return false;
            }
        }
        return true;
    }

    Family loaded(const Family &g) const {
        Family out;
        for (const auto &p:f) for (const auto &z:g) {
            auto q=merge_at_root(p,z);
            if (!covers(f,q)) add_ac(out,q);
        }
        return out;
    }



    Family diff(const Family&a,const Family&b){
        Family out;for(auto& p:a)if(!covers(b,p))out.push_back(p);return out;
    }
    bool verify(const Family &stems,const Family &fork) {
        if (!ordinary_proof.verify()||!prepare()) return false;
        prepare_coarse();
        g=stems;
        for (const auto &p:fork) add_ac(g,p);
        for (const auto &p:f) add_ac(g,p);
        deep=loaded(stems);
        for (const auto &p:loaded(fork)) add_ac(deep,p);
        for (const auto &p:f) add_ac(deep,p);

        // A weak candidate discarded during search only.
        Profile reject;
        reject.t=1;
        reject.v={-1000,-1000,-3,-3,-3,-3,2,-1000,-8,-8,-3,-3,-8,-8,-3,-3,-8,-8,-8,-8,
                  -3,-3,2,-1000,-3,-3,-3,-3,-3,-3,-3,-1000,-3,-1000,-6,-6,-6,-11,-6,-6};
        declined.push_back(reject);
        Family prev,prev_deep;
        for (int stage=0;stage<16;stage++) {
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

        // Verification with the two families frozen. The construction
        // order, iteration limit and candidate veto are not used.
        generating=false;
        rescued=trials=0;
        for (const auto *h:{&f,&stems,&fork})
            for (const auto &q:*h) if (!covers(g,q)) return false;
        for (const auto &q:g) for (const auto &p:f) {
            auto w=M(p,q);
            if (!good(w)||!covers(g,w)||!covers(deep,w)) return false;
        }
        if (!short_trials(deep)||!bridge_tests(g)) return false;
        cout<<"graft right "<<g.size()<<" upper "<<deep.size()<<" parents "<<g.size()*f.size()<<'\n';
        cout<<"hard "<<hard.size()<<" tests "<<final_tests<<" combined "<<trials
            <<" strips "<<rescued<<" triangles "<<tris<<" square "<<squares<<"/"<<passed<<'\n';
        return true;
    }
};
} // namespace

#ifndef CHECK_CACTUS_GRAFT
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
    return Routing(f).verify(stems.extra,fork.g)?0:1;
}
#endif
