// Attaching a path of six cactus-rooted vertices across a cactus.
// Include the full cactus and six-point certificates.
#define CHECK_CACTUS_LOCAL
#include "check_cactus_all.cpp"

namespace {
// The last vertex of the cut arm has a bare predecessor.
// If the preceding vertex is vacant too, one move suffices for repair.
Profile one_move(const Profile &p) {
    auto q=lift_B(p,p.t);
    for (int j=0;j<S;j+=2) if (p.v[j]!=missing)
        q.v[j]=max(q.v[j],p.v[j]+5*(p.t-1));
    for (int j=S;j<N;++j) if (p.v[j]!=missing) {
        auto [a,b]=slots[j-S];
        q.v[j]=max(q.v[j],p.v[j]+5*(2*p.t-2+(a%2)+(b%2)));
    }
    q.normalize();
    return q;
}

// For every fixed parent there must be some cut yielding a covered
// result after attaching the charged arm. The cut may depend on the parent.
bool side(const Cycles &c, const Row &u) {
    Family trials;
    for (int i=0;i<6;++i) if (!(u[i]&1)) {
        trials.push_back(c.arm(u,i,0,true));
        if (i<2 || c.at(u[i-1]).v[0]==missing) continue;
        auto a=merge_at_root(c.at(u[i-1]),one_move(c.at(u[i])));
        auto b=drop_full(merge_at_root(c.at(u[i-2]),a));
        auto w=max_v(b,c.arm(u,i,i-2,true),b.t);
        for (int j=i-3;j>=0;--j) w=merge_at_root(c.at(u[j]),w);
        trials.push_back(w);
    }
    for (const auto &p:c.f) {
        bool ok=false;
        for (const auto &q:trials)
            if (covers(c.f,merge_at_root(p,q))) { ok=true; break; }
        if (!ok) return false;
    }
    return true;
}

bool arms(const Family &f) {
    Cycles c(f,f);
    auto rows=c.pairs();
    vector<Row> follow(2*f.size());
    for (const auto &u:rows) follow[u[0]].push_back(u[1]);
    for (int i=2;i<6;++i) rows=c.extend(rows,follow);
    for (const auto &q:c.attachable) for (const auto &p:f)
        if (!covers(f,merge_at_root(p,q))) return false;
    size_t bare=0;
    for (auto u:rows) {
        if (all_of(u.begin(),u.end(),[&](int a){ return c.at(a).v[0]!=missing; })) {
            ++bare;
            continue; // the six-point certificate
        }
        if (side(c,u)) continue;
        reverse(u.begin(),u.end());
        if (!side(c,u)) return false;
    }
    cout<<"length_six "<<rows.size()<<" bare "<<bare
        <<" decorated "<<rows.size()-bare<<'\n';
    return true;
}

// Assemble a triangle without ever landing outside it in a repair.
// x is the parent. a and b are the profiles on the other vertices.
bool triangles(const Family &f) {
    Cycles c(f,f);
    size_t direct=0,remaining=0;
    for (size_t i=0;i<f.size();++i) for (size_t j=0;j<=i;++j) {
        const auto &a=f[i], &b=f[j];
        Family single;
        // Exclude a smaller-weight vertex and remove its edge to x.
        if (a.t<=b.t) single.push_back(merge_at_root(b,lift_B(a,a.t)));
        if (b.t<=a.t) single.push_back(merge_at_root(a,lift_B(b,b.t)));
        if (any_of(single.begin(),single.end(),[&](const auto &q){
                return c.joins_any_parent(q); })) { ++direct; continue; }
        ++remaining;
        for (const auto &p:f) {
            int t=p.t*(1-max(a.t,b.t));
            Profile z;
            for (const auto &q:single) z=max_v(z,merge_at_root(p,q),t);
            // Cut an edge at x. Repair if x is occupied.
            for (const auto &q:{merge_at_root(a,b),merge_at_root(b,a)}) {
                auto w=merge_at_root(p,q);
                z=max_v(z,lift_B(w,w.t-t),t);
            }
            // Cut the edge opposite x. Require one endpoint vacant.
            int delta=a.t*b.t;
            for (int k:{0,1}) {
                auto y=drop_full(k?a:b);
                const auto &v=k?b:a;
                z=max_v(z,shift_v(merge_at_root(merge_at_root(p,y),v),delta),t);
                z=max_v(z,shift_v(merge_at_root(merge_at_root(p,v),y),delta),t);
            }
            if (!covers(f,z)) return false;
        }
    }
    for (const auto &q:c.attachable) for (const auto &p:f)
        if (!covers(f,merge_at_root(p,q))) return false;
    cout<<"triangle shortcut "<<direct<<" remaining "<<remaining
        <<" parent_tests "<<remaining*f.size()<<'\n';
    return true;
}
} // namespace

int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    return arms(f) && triangles(f) ? 0 : 1;
}
