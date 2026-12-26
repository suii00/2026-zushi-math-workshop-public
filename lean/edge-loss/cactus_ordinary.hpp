#pragma once

namespace {
// The sole distinguished table is tag=M(e,child). The certified
// construction retains this decomposition, not just its lower bounds.
struct Ordinary : Cycles {
    static constexpr size_t child=177, tag=215, omit=355;
    Family plain;
    explicit Ordinary(const Family &a):Cycles(a,a) {
        for (size_t i=0;i<f.size();++i) if (i!=tag&&i!=omit) plain.push_back(f[i]);
    }

    bool support(const Profile &p,const Profile &q) const {
        auto z=M(p,q);
        if (covers(plain,z)) return true;
        if (bare(p)&&weaker(f[child],q)) return true;
        if (&p==&f[tag]) {
            auto h=M(M(leaf(),q),f[child]);
            if (covers(plain,max_v(z,h,z.t))) return true;
        }
        return false;
    }

    bool accepts(const Profile &q) const {
        for (size_t i=0;i<f.size();++i) {
            if (!covers(f,M(f[i],q))) return false;
            if (i!=omit && !support(f[i],q)) return false;
        }
        return true;
    }

    bool universal(const Profile &q) {
        if (covers(attachable,q)) return true;
        if (!accepts(q)) return false;
        add_ac(attachable,q);
        return true;
    }

    // This is the short-cycle check of CactusAll. At the last
    // attachment require an ordinary table distinct from tag and omit.
    bool finish(const Row &u,int a) {
        int m=static_cast<int>(u.size());
        int avoid=weight(u,0,m),opt=max(avoid,a+weight(u,1,m-1)),t=opt-avoid;
        int chosen=t;
        for (int s:u) chosen+=s&1;
        if (chosen!=opt || (t&&((u.front()|u.back())&1))) return true;
        bool exchange=m==3&&a&&at(u[0]).t&&at(u[1]).t&&at(u[2]).t;
        Family single;
        vector<pair<Profile,Profile>> split;
        for (int i=0;i<m;++i) if (exchange || !(u[i]&1)) {
            if (i==0) single.push_back(arm(u,0,m-1,true));
            else split.emplace_back(arm(u,i-1,0,false),arm(u,i,m-1,true));
            if (i==m-1) single.push_back(arm(u,m-1,0,true));
            else split.emplace_back(arm(u,i,0,true),arm(u,i+1,m-1,false));
        }
        const Profile whole[2]={arm(u,0,m-1,false),arm(u,m-1,0,false)};
        for (const auto &p:f) if (p.t==a && &p!=&f[omit]) {
            ++checks;
            Profile z;
            auto use=[&](const Profile &q) {
                z=max_v(z,q,t);
                return covers(plain,z);
            };
            bool done=false;
            for (const auto &q:single) if (use(M(p,q))) { done=true; break; }
            if (done) continue;
            for (const auto &[q,r]:split)
                if (use(M(M(p,q),r))||use(M(M(p,r),q))) { done=true; break; }
            if (done) continue;
            for (const auto &q:whole) {
                auto tree=M(p,q);
                int delta=tree.t-t;
                if (delta<0||delta>1) return false;
                if (use(lift_B(tree,delta))) { done=true; break; }
            }
            if (!done) return false;
        }
        return true;
    }

    bool verify() {
        if (f.size()!=487 || !bare(f[0])) return false;
        auto q=M(leaf(),f[child]);
        if (!weaker(f[tag],q)||!weaker(q,f[tag])) return false;
        Family paths;
        for (auto p=leaf();!covers(paths,p);p=M(leaf(),p)) paths.push_back(p);
        Twin twin;
        for (const auto &p:f) if (&p!=&f[omit]) {
            for (const auto &r:f)
                if (!support(p,r) || !covers(plain,M(p,twin(r)))) return false;
            for (const auto &r:paths) if (!covers(plain,cycle(p,r))) return false;
        }

        auto rows=pairs();
        for (const auto &p:attachable) if (!accepts(p)) return false;
        vector<Row> following(2*f.size());
        for (const auto &u:rows) following[u[0]].push_back(u[1]);
        for (int m=2;m<=20;++m) {
            if (rows.empty()) {
                cout<<"refined intervals "<<m<<" checks "<<checks<<endl;
                return true;
            }
            for (const auto &u:rows) {
                auto one=[&](int s){return bare(at(s));};
                if (all_of(u.begin(),u.end(),one)) continue;
                if (m==3&&one(u[0])&&one(u[2])) continue;
                if (Row(u.rbegin(),u.rend())<u) continue;
                for (int a:{0,1}) if (!finish(u,a)) return false;
            }
            Rows next;
            for (const auto &u:rows) for (int s:following[u.back()]) {
                Row v(u.begin()+1,u.end());
                v.push_back(s);
                if (!rows.contains(v)) continue;
                v.insert(v.begin(),u.front());
                if (!(v.front()&1)&&universal(arm(v,0,m,true))) continue;
                if (!(v.back()&1)&&universal(arm(v,m,0,true))) continue;
                next.insert(std::move(v));
            }
            rows=std::move(next);
        }
        return false;
    }
};
} // namespace
