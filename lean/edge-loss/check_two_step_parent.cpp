// TwoStepParent.md. Move the tree prices towards an arbitrary inner graph
// through one bridge. Never use the unknown compulsory bit of that graph.
#include "twin_entrance.hpp"

namespace {
Credits one_leaf() {
    Credits credit;
    for (int i=0;i<W;++i) {
        int held=1,s=0;
        for (char c:words[i]) {
            if (c=='U') { s+=held; held=1; }
            else { s+=(c=='C'); held=0; }
        }
        credit[2*i+1]=1-fee[i]-5*s;
        credit[2*i]=credit[2*i+1]-5*held;
    }
    return credit;
}

P price(const P &t) {
    P c; // The bit of a price row is a dummy, always zero.
    static const auto f=one_leaf();
    for (auto [k,i,j]:single_rules) if (t.v[i]!=missing)
        c.v[j]=max(c.v[j],f[k]+t.v[i]+5*t.t);
    for (auto [k,a,b,r,s]:double_rules) if (t.total(a,b)!=missing) {
        int z=k<S?2*f[k]:f[slots[k-S].first]+f[slots[k-S].second];
        z+=t.total(a,b)+10*t.t;
        if (s<0) c.v[r]=max(c.v[r],z);
        else if (r==s) c.v[r]=max(c.v[r],(z+(z>0))/2);
    }
    for (int i=0;i<S;i+=2) c.v[i+1]=max(c.v[i+1],c.v[i]);
    for (int i=S;i<N;++i) {
        auto [a,b]=slots[i-S];
        c.v[i]=max(c.v[i],c.total(a,b));
    }
    return c;
}

bool reaches(const P &z,const P &c,int lower=0) {
    for (int i=0;i<S;++i) if (z.v[i]+c.v[i]>=lower) return true;
    for (int i=S;i<N;++i) if (z.v[i]+c.v[i]>=2*lower-1) return true;
    return false;
}

struct Sweep {
    const TwinInput &g;
    F costs;
    explicit Sweep(const TwinInput &data) : g(data) {
        for (const auto &t:g.zero) add_ac(costs,price(t));
        for (const auto &t:g.zero) assert(covers(costs,price(t)));
        cout<<"prices "<<costs.size()<<endl;
    }
    bool all(const P &z,int lower=0) const {
        for (const auto &c:costs) if (!reaches(z,c,lower)) return false;
        return true;
    }
    void bridge(int j) const {
        long count=0;
        for (const auto &p:g.at(5-j)) if (large(p))
            for (const auto &q:g.at(j)) if (large(q)) {
                ++count;
                assert(all(M(p,q)));
            }
        cout<<"bridge "<<j<<" pairs "<<count<<endl;
    }

    // An insufficient price can only come from a two-leaf star. Trace
    // the actual tree decomposition before using its two distinct leaves.
    void star(const P &p,const P &z) const {
        auto e=leaf();
        assert(reaches(z,price(e),-5));
        for (const auto &a:g.zero) for (const auto &b:g.zero) {
            if (reaches(z,price(M(a,b)),-5)) continue;
            assert(&a==&g.zero[1] && !large(b));
            for (const auto &u:g.zero) for (const auto &v:g.zero) {
                auto prev=M(u,v);
                if (!weaker(a,prev)) continue;
                if (reaches(z,price(M(prev,e)),-5)) continue;
                assert(!large(u) && !large(v));
                assert(p.v[index_of("UCU_")]>=0);
            }
        }
    }

    void cut(int j) const {
        F right;
        for (const auto &q:g.at(j)) {
            if (j==0) right.push_back(q);
            else add_ac(right,reserve(q));
        }
        long pairs=0,miss=0,stars=0;
        for (const auto &p:g.at(4-j)) if (large(p)) for (const auto &q:right) {
            ++pairs;
            // For j=0 the raw rows identify the single vertex. The
            // output bit of obligatory is immaterial to the price test.
            auto z=j ? M(p,q) : (p.t ? obligatory(p,q) : M(p,reserve(q)));
            if (all(z)) continue;
            ++miss;
            if (!p.t) assert(q.t);
            else {
                assert(j==4 || q.t);
                assert(j!=2 && j!=3);
            }
            if (all(z,-5)) continue;
            ++stars;
            assert(!p.t && j==0 && q.t && !large(q));
            star(p,z);
        }
        cout<<"cut "<<j<<" pairs "<<pairs<<" misses "<<miss<<" stars "<<stars<<endl;
    }
};
} // namespace

#ifndef CHECK_SECOND_CUT
int main(int argc,char **argv) {
    assert(argc==2);
    TwinInput g(argv[1]);
    Sweep test(g);
    for (int j=0;j<=4;++j) test.cut(j);
    for (int j=1;j<=4;++j) test.bridge(j);
}
#endif
