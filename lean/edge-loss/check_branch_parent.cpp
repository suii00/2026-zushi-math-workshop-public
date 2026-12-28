// BranchParent.md. At least two components contributing to the rank at p.
#include "twin_entrance.hpp"

namespace {
Credits prices(bool leave_free) {
    Credits credit;
    for (int i=0;i<W;++i) {
        int held=1,s=0;
        for (char c:words[i]) {
            if (c=='U') { s+=held; held=1; }
            else { s+=(c=='C'); held=0; }
        }
        credit[2*i+1]=1-fee[i]-5*s;
        credit[2*i]=credit[2*i+1]-5*(!leave_free || held);
    }
    return credit;
}

bool enough(const P &z,bool leave_free=false) {
    static const auto fixed=prices(false),open=prices(true);
    const auto &c=leave_free?open:fixed;
    for (int i=0;i<S;++i) if (z.v[i]+c[i]+5*z.t>=0) return true;
    for (int i=S;i<N;++i) {
        auto [a,b]=slots[i-S];
        if (z.v[i]+c[a]+c[b]+10*z.t>=-1) return true;
    }
    return false;
}

bool both(const P &t,const P &a,const P &b,bool leave_free=false) {
    auto z=M(M(t,b),a);
    if (enough(z,leave_free)) return true;
    return enough(max_v(z,M(M(t,a),b),z.t),leave_free);
}

struct Branches {
    const TwinInput &g;
    const P e=leaf();
    array<F,5> left;
    vector<pair<P,P>> hard;
    explicit Branches(const TwinInput &data) : g(data) {}

    void project(int r) {
        long pairs=0,failed=0;
        for (const auto &s:g.at(r)) if (large(s))
            for (const auto &y:g.at(5-r)) if (large(y)) {
                ++pairs;
                if (enough(M(y,s))) continue;
                ++failed;
                add_ac(left[r],s);
            }
        cout<<"part "<<r<<" pairs "<<pairs<<" misses "<<failed
            <<" projected "<<left[r].size()<<endl;
    }

    void together(int i,int j) {
        long pairs=0,failed=0;
        for (const auto &t:g.at(5-i-j))
            for (const auto &a:left[i]) for (const auto &b:left[j]) {
                ++pairs;
                if (both(t,a,b)) continue;
                ++failed;
                assert(i==4 && j==1 && !large(t));
                if (both(e,a,b,true)) continue;
                assert(a.t && b.t);
                for (int r=0;r<5;++r) for (int s=0;s<5;++s) {
                    auto u=arm_round(a,r),v=arm_round(b,s);
                    if (!both(e,u,v,true)) hard.emplace_back(u,v);
                }
            }
        cout<<"together "<<i<<j<<" pairs "<<pairs<<" empty misses "<<failed<<endl;
    }

    void reduced(int i,int j) const {
        F rows;
        for (const auto &b:g.at(j)) if (large(b)) add_ac(rows,M(e,b));
        for (const auto &p:rows) for (const auto &a:g.at(i)) assert(enough(M(p,a)));
        cout<<"lower "<<i<<j<<" pairs "<<rows.size()*g.at(i).size()<<endl;
    }

    void unicyclic() const {
        map<int,F> by_row;
        int number=0;
        for (const auto &[a,b]:hard) {
            int key=0;
            while (key<number && by_row.at(key)[0].v!=b.v) ++key;
            if (key==number) {
                ++number;
                by_row[key].push_back(b);
            }
            by_row[key].push_back(a);
        }
        cout<<"hard "<<hard.size()<<" rows "<<number<<endl;
        long attempts=0;
        auto check=[&](const P &z) {
            assert(z.t);
            ++attempts;
            for (const auto &entry:by_row) {
                const auto &f=entry.second;
                auto u=max_v(f[0],z,1);
                auto v=M(e,u);
                for (size_t i=1;i<f.size();++i) {
                    auto x=M(v,f[i]);
                    if (enough(x,true)) continue;
                    assert(enough(max_v(x,M(M(e,f[i]),u),x.t),true));
                }
            }
        };
        for (int i:{0,1}) for (const auto &p:g.at(i)) for (const auto &q:g.at(1-i)) {
            auto z=M(p,q);
            if (!z.t) check(M(e,z));
            else if (large(p)) check(z);
        }
        for (const auto &p:g.zero) if (large(p)) {
            auto z=M(e,p);
            check(M(e,lift_B(z,z.t)));
            if (p.t) for (const auto &q:g.zero) check(obligatory(p,q));
        }
        cout<<"recomputed "<<attempts<<endl;
    }
};
} // namespace

int main(int argc,char **argv) {
    assert(argc==2);
    TwinInput g(argv[1]);
    Branches test(g);
    test.project(1);
    test.project(4);
    test.together(4,1);
    test.unicyclic();
    test.reduced(3,1);
    test.reduced(4,0);
    test.project(2);
    test.project(3);
    test.together(3,2);
    test.together(3,1);
    test.together(2,2);
    test.together(2,1);
}
