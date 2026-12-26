// Root in the tree component of a mandatory apex. See CactusWood.md.
#define CHECK_CACTUS_GRAFT
#include "check_cactus_graft.cpp"

namespace {
struct Wood: Routing {
    map<Row,Profile> memo;
    static constexpr int first=487;
    explicit Wood(const Family &a):Routing(a) {
        g=f;
        memo[{}]=leaf();
    }

    // Labels below first cut at the contact itself. Larger labels
    // cut at the parent of a leaf contact, keeping the leaf with it.
    Profile branch(int i) const {
        if (i>=first) return M(leaf(),lift_B(f[i-first],0));
        return lift_B(f[i],f[i].t);
    }
    Profile root(const Row &r) {
        if (memo.contains(r)) return memo.at(r);
        Profile z;
        z.t=1;
        for (size_t i=0;i<r.size();i++) {
            if (i&&r[i]==r[i-1]) continue;
            Row v=r;
            v.erase(v.begin()+i);
            z=max_v(z,M(root(v),branch(r[i])),1);
        }
        memo[r]=z;
        return z;
    }
    Profile append(Row r,int i) {
        r.push_back(i);
        sort(r.begin(),r.end());
        return root(r);
    }
    // A singleton contact forces its parent to be mandatory in
    // the parent's off-path part. For a last contact the apex has
    // no omitted incident edges. The parent may then be the root.
    bool via_parent(const Row &r,const Profile &z,bool last) {
        if (!r.empty()&&r.back()>=first) return false;
        auto v=M(leaf(),z);
        for (const auto &p:f) if (p.t) {
            auto y=M(p,v);
            if ((good(y)||(!last&&bare(p)))&&admit(y)) continue;
            if (!last&&bare(p)&&admit(lift_B(append(r,first),0))) continue;
            return false;
        }
        return true;
    }

    bool choices() {
        set<Row> prev{{}};
        for (int d=1;d<=4&&!prev.empty();d++) {
            set<Row> next;
            size_t tried=0,parents=0;
            for (const auto &r:prev) {
                auto x=root(r),z=lift_B(x,0);
                if (admit(z)) continue;
                bool full=d==4&&admit(x);
                for (int i=0;i<first;i++) {
                    if (d==1&&!i) {
                        // The first marked leaf is chosen to have
                        // no marked sibling. Its parent is not the root.
                        auto u=M(leaf(),z);
                        for (int j=0;j<first;j++) if (f[j].t&&!admit(M(f[j],u)))
                            next.insert({first+j});
                        continue;
                    }
                    if (admit(M(f[i],z))) continue;
                    ++tried;
                    if (d==4&&!full&&!admit(M(f[i],x))&&(i||!via_parent(r,x,true)))
                        return false;
                    auto a=r;
                    a.push_back(i);
                    sort(a.begin(),a.end());
                    if (admit(lift_B(root(a),0))) continue;
                    if (!i&&via_parent(r,z,false)) {
                        ++parents;
                        continue;
                    }
                    next.insert(a);
                }
            }
            cout<<"stage "<<d<<" prefixes "<<prev.size()<<" cuts "<<tried
                <<" parents "<<parents<<" next "<<next.size()<<endl;
            prev=std::move(next);
        }
        return prev.empty();
    }

    bool verify() {
        if (f.size()!=first||!bare(f[0])) return false;
        if (!choices()) return false;
        generating=false;
        for (const auto &p:f) if (!covers(g,p)) return false;
        for (const auto &q:g) for (const auto &p:f) {
            auto w=M(p,q);
            if (!good(w)||!covers(g,w)) return false;
        }
        if (!choices()) return false;
        cout<<"right "<<g.size()<<" bridges "<<g.size()*f.size()<<endl;
        return true;
    }
};
}
int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    return Wood(f).verify()?0:1;
}
