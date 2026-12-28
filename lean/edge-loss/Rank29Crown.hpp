#pragma once
// TwoContacts.md. At least two bridges beyond the entry, and any
// number of additional tree children at that entry.
#include "Rank29Prices.hpp"

namespace {
namespace rank29 {
Prices two_levels(const Rows &trees) {
    Wires w;
    vector<Bridge> maps;
    for (const auto &t:trees) maps.emplace_back(t);
    Prices here={Price::base(1),Price::base(0)};
    for (int level=1;level<=2;++level) {
        Prices next;
        auto step=[&](bool audit) {
            for (const auto &p:here) {
                Source src(w,p);
                for (const auto &m:maps) for (int b:{0,1}) if (m.output(b)==p.t) {
                    auto q=m.apply(src,b);
                    if (audit) assert(covers_price(next,q));
                    else insert_price(next,q);
                }
            }
        };
        step(false);
        step(true);
        cout<<"level "<<level<<" prices "<<next.size()<<endl;
        here.swap(next);
    }
    return here;
}

Prices crown(const Rows &trees) {
    Certificate stem(trees,false,two_levels(trees));
    stem.report();
    Certificate branches(trees,true,stem.prices);
    branches.report();
    return branches.prices;
}

// Pull an exterior price through a local patch directly to a profile's
// 34 single and six paired fields. Missing terms are never operands.
Profile pull(const RootPatch &patch,int delta,const Price &c,int bit) {
    const auto &tab=patch.tab;
    auto value=[&](int i,int j) {
        int v=missing;
        for (int k=0;k<S;++k) if (tab[k][i]!=missing)
            for (int l=0;l<S;++l) if (tab[l][j]!=missing) {
                int t=c.total(k,l);
                if (t>=-2*cap) v=max(v,t+tab[k][i]+tab[l][j]-10*delta);
            }
        return v;
    };
    Profile p;
    p.t=bit;
    for (int i=0;i<S;++i) {
        int a=value(i,i);
        if (a!=missing) p.v[i]=(a+(a>0))/2;
        if (i%2) p.v[i]=max(p.v[i],p.v[i-1]);
    }
    for (int i=S;i<N;++i) {
        auto [a,b]=slots[i-S];
        p.v[i]=max(value(a,b),p.total(a,b));
    }
    return p;
}

struct Requirements {
    Prices outer;
    Rows inner;
    bool pass(const Profile &p) const {
        for (const auto &q:inner) if (p.t==q.t) {
            bool ok=false;
            for (int i=0;i<N;++i) if (p.v[i]+q.v[i]+(i>=S)>=0) {
                ok=true;
                break;
            }
            if (!ok) return false;
        }
        return true;
    }

    // First compare directly, then use the pulled-back prices. Keep
    // the original prices as well, for a different cut on the same graph.
    void reduce(const Prices &prices,const RootPatch &patch,
                const Rows &input,int bit,int delta,int output) {
        Rows v;
        for (const auto &p:input) if (large(p) && p.t==bit) v.push_back(p);
        assert(!v.empty());
        Rows forward;
        for (const auto &p:v) forward.push_back(patch.use(p,delta,output));
        int total=0;
        auto before=inner.size();
        for (const auto &c:prices) if (c.t==output) {
            if (all_of(forward.begin(),forward.end(),
                       [&](const auto &p){return c.pass(p);})) continue;
            ++total;
            auto q=pull(patch,delta,c,bit);
            Requirements test{{},{q}};
            if (all_of(v.begin(),v.end(),[&](const auto &p){return test.pass(p);})) continue;
            outer.push_back(c);
            inner.push_back(q);
        }
        cout<<"bit "<<bit<<" output "<<output<<" direct misses "<<total
            <<" pending "<<inner.size()-before<<endl;
    }
};
} // namespace rank29
} // namespace
