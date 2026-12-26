// See CactusFork.md. Two bridge routes in the cactus to distinct contacts.
#ifndef CHECK_CACTUS_LOCAL
#define CHECK_CACTUS_LOCAL
#include "check_cactus_all.cpp"
#endif
#include "cactus_route.hpp"

namespace {
bool bare(const Profile &p) { return p.v[0]!=missing; }
Profile M(const Profile &x,const Profile &y) { return merge_at_root(x,y); }

// Join two optional contact components via a bare apex. The two arms
// have L and R bare vertices respectively. Output at their outer ends.
// Bit L is the apex, with the two contact roots outside this bit mask.
struct Arcs {
    int L,R;
    bool endpoint; // place the apex at the first endpoint instead (both lengths 1)
    int tab[S][S][S];

    Arcs(int left,int right,bool end=false):L(left),R(right),endpoint(end) {
        assert(!end||(left==1&&right==1));
        for (auto &a:tab) for (auto &b:a) for (auto &c:b) c=missing;
        for (int i=0;i<W;++i) for (int j=0;j<W;++j)
            for (int k=0;k<W;++k) record(i,j,k);
    }

    void record(int i,int j,int k) {
        int last=1<<(L+R),mid=1<<L;
        bool seen[5][5][5][128]={};
        vector<array<int,4>> todo{{0,0,0,2*last-1}};
        while (!todo.empty()) {
            auto [u,v,w,s]=todo.back();
            todo.pop_back();
            if (seen[u][v][w][s]) continue;
            seen[u][v][w][s]=true;
            char x=words[i][u],y=words[j][v],z=words[k][w];
            if (!x && !y && !z) {
                int left=mid-1,right=(last*2-1)^(mid*2-1);
                int adjacent=(s&(s>>1)) & ((left>>1)|(right&(right>>1)));
                if (!adjacent) {
                    int score=5*(__builtin_popcount(s)-2*!!(s&(endpoint?1:mid)));
                    for (int l=!!(s&((mid>>1)|mid));l<2;l++)
                        for (int h=!!(s&(mid|(mid<<1)));h<2;h++)
                            for (int d=0;d<=!(s&(1|last));d++) {
                                auto &val=tab[2*k+d][2*i+l][2*j+h];
                                val=max(val,score);
                            }
                }
            }
            for (int side:{0,1}) {
                int m=side?R:L,low=side?mid*2:1;
                char g=side?y:x;
                auto go=[&](int p,int q,int t) {
                    todo.push_back({u+p*(1-side),v+p*side,w+q,s^t});
                };
                int end=side?last:1,close=side?(mid<<1):(mid>>1);
                // A jump using the contact component and one or both
                // adjacent bare vertices.
                for (int t:{close,mid})
                    if ((g=='U'&&!(s&t))||(g=='L'&&(s&t))) go(1,0,t);
                if (g=='D'&&(!!(s&close)!=!!(s&mid))) go(1,0,close|mid);
                if ((z=='D'&&(s&end))||(z=='C'&&!(s&end))) go(0,1,end);
                if (m==1) {
                    if ((s&end)&&((z=='U'&&g=='D')||(z=='L'&&g=='C'))) go(1,1,end);
                } else {
                    int q=low*2;
                    if ((s&end)&&((z=='U'&&(s&q))||(z=='L'&&!(s&q)))) go(0,1,end|q);
                    if ((s&close)&&((g=='C'&&(s&q))||(g=='D'&&!(s&q)))) go(1,0,close|q);
                    if (((s/low)&7)==3||((s/low)&7)==6) go(0,0,7*low);
                }
            }
            // Jump over the apex.
            if ((s&mid)&&((x=='D'&&y=='C')||(x=='C'&&y=='D')))
                todo.push_back({u+1,v+1,w,s^mid});
        }
    }

    Profile use(const Profile &p,const Profile &q) const {
        Profile t;
        t.t=1;
        int shift=1+L+R-5*((L+R+2)/2);
        if (endpoint) {
            assert(!p.t);
            shift=3-5*(2-q.t);
        }
        for (int k=0;k<S;k++) for (int i=0;i<S;i++) for (int j=0;j<S;j++)
            if (p.v[i]!=missing && q.v[j]!=missing && tab[k][i][j]!=missing)
                t.v[k]=max(t.v[k],p.v[i]+q.v[j]+shift+tab[k][i][j]);
        t.normalize();
        return t;
    }
};

// A is the ordinary arm, Z has the apex attached at the contact.
// For len>=0, the arm consists of the contact component X followed
// by len bare vertices. len=-1 denotes a general arm.
struct Arm {
    Profile a,z;
    int len;
    Profile x;
    Profile mid{}; // in the optional extended search len=4,5 means a non-bare
                   // middle of a two- or three-step arm, respectively
};
using Bundle=vector<Arm>;
bool below(const Arm &a,const Arm &b) {
    if (a.len!=-1 && (a.len!=b.len || !weaker(a.x,b.x) || !weaker(a.mid,b.mid))) return false;
    return weaker(a.z,b.z)&&weaker(a.a,b.a);
}
bool covered_pair(const Bundle &b,const Arm &z) {
    for (const auto &x:b) if (below(x,z)) return true;
    return false;
}
Arm extend_arm(const Arm &a,const Profile &p,bool extra=false) {
    int len=a.len>=0 && a.len<3 && bare(p)?a.len+1:-1;
    if (extra && a.len==1 && !bare(p)) len=4;
    if (extra && a.len==4 && bare(p)) len=5;
    return {M(p,a.a),M(p,a.z),len,a.x,extra&&a.len==1?p:a.mid};
}

struct Fork {
    const Family &f;
    Family g,s,unsafe;
    vector<Bundle> arms;
    Twin twin;
    OneVertex hub{false},square{true};
    map<pair<int,int>,Arcs> arcs;
    bool searching=true;
    size_t ancestors=0,siblings=0,ambiguous=0,diagonal=0,twins=0,paths=0,arches=0;

    explicit Fork(const Family &cactus):f(cactus) {
        for (const auto &p:f) add_ac(s,lift_B(p,p.t));
    }

    bool safe(const Profile &p) const { return covers(f,p)||covers(g,p); }

    // Search only. Try closing a proposed state under arbitrary
    // additions of ordinary parents, keeping only the minimal tables.
    bool rejected(const Profile &z) const {
        for (const auto &h:unsafe) if (weaker(z,h)) return true;
        return false;
    }
    bool admit(const Profile &z) {
        if (safe(z)) return true;
        if (!searching || rejected(z)) return false;
        Family cur{z},prev;
        for (;;) {
            Family next=cur;
            for (const auto &t:cur) if (!covers(prev,t)) for (const auto &p:f) {
                auto q=M(p,t);
                if (!good(q)||rejected(q)) {
                    unsafe.push_back(z);
                    return false;
                }
                if (!safe(q)) add_ac(next,q);
            }
            if (all_of(next.begin(),next.end(),[&](auto &t){return covers(cur,t);})) break;
            prev=std::move(cur);
            cur=std::move(next);
        }
        for (auto &t:cur) add_ac(g,t);
        return true;
    }

    Bundle candidates(const Profile &seed,bool extra=false) {
        Bundle out,b,prev;
        auto add=[&](Bundle &v,const Arm &t) {
            if (admit(t.z)) return;
            if (t.len>=0) out.push_back(t);
            else if (!covered_pair(v,t)) {
                erase_if(v,[&](const auto &x){return below(t,x);});
                v.push_back(t);
            }
        };
        for (const auto &t:f) add(b,{t,M(t,seed),0,t});
        for (size_t i=0;i<out.size();i++) {
            auto a=out[i];
            for (const auto &p:f) add(b,extend_arm(a,p,extra));
        }
        for (;;) {
            Bundle n=b;
            for (const auto &t:b) if (!covered_pair(prev,t))
                for (const auto &p:f) add(n,extend_arm(t,p,extra));
            if (all_of(n.begin(),n.end(),[&](auto &t){return covered_pair(b,t);})) break;
            prev=std::move(b);
            b=std::move(n);
        }
        out.insert(out.end(),b.begin(),b.end());
        return out;
    }

    template<class Target>
    bool solve(size_t i,Target &target,bool extra=false) {
        const auto &b=arms[i];
        size_t n=b.size();
        if (!n) return true;
        auto root=s[i];
        vector<vector<bool>> risky(f.size(),vector<bool>(n));
        for (size_t h=0;h<f.size();h++) for (size_t j=0;j<n;j++)
            risky[h][j]=!target.safe(M(f[h],b[j].z));
        for (size_t h=0;h<f.size();h++) {
            vector<Profile> o(n),q(n);
            vector<size_t> index(n);
            ancestors+=n;
            siblings+=n*(n+1)/2;
            for (size_t j=0;j<n;j++) {
                auto &[a,z,l,v,mid]=b[j];
                o[j]=M(f[h],a);
                q[j]=M(f[h],z);
                while (index[j]<f.size()&&!weaker(f[index[j]],o[j])) index[j]++;
                if (index[j]==f.size()) return false;
                if (!risky[h][j]) continue;
                // The junction itself is the second contact.
                auto w=max_v(q[j],M(o[j],root),q[j].t);
                w=max_v(w,M(M(f[h],root),a),w.t);
                if (bare(f[h])) w=max_v(w,hub.use(a,root),w.t);
                if (!l) w=max_v(w,M(f[h],both(v,root)),w.t);
                if (!target.admit(w)) {
                    if (l==1) {
                        ++diagonal;
                        w=max_v(w,M(f[h],square.use(v,root)),w.t);
                    } else if (extra && (l==3||l==5) && !v.t && bare(root)) {
                        static const Arcs long_arm(1,1,true);
                        ++arches;
                        w=max_v(w,M(f[h],long_arm.use(v,mid)),w.t);
                    } else return false;
                    if (!target.admit(w)) return false;
                }
            }
            for (size_t j=0;j<n;j++) for (size_t k=0;k<=j;k++) {
                if (!risky[index[j]][k]||!risky[index[k]][j]) continue;
                ++ambiguous;
                auto &[a,z,l,v,mid]=b[j];
                auto &[d,r,m,u,unused]=b[k];
                auto w=M(o[j],r);
                for (auto t:{M(o[k],z),M(q[j],d),M(q[k],a)}) w=max_v(w,t,w.t);
                if (bare(f[h])) {
                    w=max_v(w,hub.use(a,r),w.t);
                    w=max_v(w,hub.use(z,d),w.t);
                }
                if (target.admit(w)) continue;
                if (!l&&!m&&bare(a)&&bare(d)) {
                    ++twins;
                    w=max_v(w,M(f[h],twin(root)),w.t);
                } else if ((l==1||l==3)&&(m==1||m==3)&&!v.t&&!u.t&&bare(root)) {
                    ++paths;
                    auto &ar=arcs.try_emplace({l,m},l,m).first->second;
                    w=max_v(w,M(f[h],ar.use(v,u)),w.t);
                } else return false;
                if (!target.admit(w)) return false;
            }
        }
        return true;
    }

    bool verify() {
        pair_rules();
        for (const auto &p:s) arms.push_back(candidates(p));
        for (size_t i=0;i<s.size();i++) if (!solve(i,*this)) return false;
        // Freeze all families and verify every transition afresh.
        searching=false;
        ancestors=siblings=ambiguous=diagonal=twins=paths=0;
        size_t total=0,active=0;
        for (const auto &p:f) if (!covers(s,lift_B(p,p.t))) return false;
        for (const auto &q:g) for (const auto &p:f) {
            auto w=M(p,q);
            if (!good(w)||!safe(w)) return false;
        }
        for (size_t i=0;i<s.size();i++) {
            const auto &b=arms[i];
            total+=b.size();
            active+=!b.empty();
            auto check=[&](const Arm &a){return safe(a.z)||covered_pair(b,a);};
            for (const auto &p:f) {
                if (!check({p,M(p,s[i]),0,p})) return false;
                for (const auto &a:b) if (!check(extend_arm(a,p))) return false;
            }
            if (!solve(i,*this)) return false;
        }
        cout<<"seeds "<<s.size()<<" active "<<active<<" arms "<<total
            <<" extra "<<g.size()<<" parents "<<g.size()*f.size()<<'\n';
        cout<<"ancestor "<<ancestors<<" siblings "<<siblings<<" direct "<<ambiguous
            <<" square "<<diagonal<<" twins "<<twins<<" paths "<<paths<<'\n';
        return true;
    }
};
} // namespace

int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    return Fork(f).verify()?0:1;
}
