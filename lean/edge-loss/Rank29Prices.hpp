#pragma once
// Exterior.md. Pull back lower bounds on R and 2R through a bridge.
// Include after the 17-word profile and its bridge rules.
#include <cstdint>

namespace {
namespace rank29 {
constexpr int cap=13;
constexpr array<int,2> anchor={2,5}; // D and U with empty root
using Line=array<int,S>;
using Table=array<Line,S>;
using Rows=vector<Profile>;

struct Price {
    int t;
    Line d;
    array<Line,2> h;

    static Price base(int bit) {
        Price c;
        c.t=bit;
        for (int i=0;i<S;++i) c.d[i]=-fee[i/2];
        for (int a:{0,1}) for (int i=0;i<S;++i)
            c.h[a][i]=c.d[i]+c.d[anchor[a]];
        return c;
    }

    // In the other entries only use the sum of two single credits.
    int total(int i,int j) const {
        if (i==anchor[0] || i==anchor[1]) return h[i==anchor[1]][j];
        if (j==anchor[0] || j==anchor[1]) return h[j==anchor[1]][i];
        return d[i]+d[j];
    }

    bool operator<=(const Price &y) const {
        if (t!=y.t) return false;
        for (int i:{2,5,4,3,13,10,11,8,14,1}) if (d[i]>y.d[i]) return false;
        for (int i=0;i<S;++i)
            if (d[i]>y.d[i] || h[0][i]>y.h[0][i] || h[1][i]>y.h[1][i]) return false;
        return true;
    }

    static int clip(int v,int m) { return v < -m ? missing : min(v,m); }

    // Only the diagonal, the unstarred/starred pairs of one word and
    // the rows 2,4,5 (with their transposes) are needed in the input.
    static Price compress(const Table &v,int bit,int plus) {
        Price c;
        c.t=bit;
        for (int i=0;i<S;++i) {
            int a=v[i][i];
            if (i&1) a=max({a,v[i-1][i],v[i][i-1],v[i-1][i-1]});
            c.d[i]=(a+(a>0))/2+plus;
        }
        for (int k:{0,1}) for (int j=0;j<S;++j) {
            int i=anchor[k];
            int best=c.d[i]+c.d[j];
            for (int a=i&~1;a<=i;++a) for (int b=j&~1;b<=j;++b)
                best=max({best,v[a][b]+2*plus,v[b][a]+2*plus});
            c.h[k][j]=clip(best,2*cap);
        }
        for (int &x:c.d) x=clip(x,cap);
        return c;
    }

    bool pass(const Profile &p) const {
        if (t!=p.t) return true;
        for (int i=0;i<S;++i) if (d[i]+p.v[i]>=0) return true;
        for (int i=S;i<N;++i) {
            auto [a,b]=slots[i-S];
            if (total(a,b)+p.v[i]>=-1) return true;
        }
        for (int a:anchor) for (int j=0;j<S;++j)
            if (total(a,j)+p.total(a,j)>=-1) return true;
        return false;
    }
};

using Prices=vector<Price>;
bool covers_price(const Prices &v,const Price &z) {
    for (const auto &p:v) if (p<=z) return true;
    return false;
}
void insert_price(Prices &v,const Price &z) {
    if (covers_price(v,z)) return;
    erase_if(v,[&](const Price &p){return z<=p;});
    v.push_back(z);
}

struct Wires {
    array<vector<pair<int,int>>,S> use;
    explicit Wires(bool right=false) {
        assert(W==17 && index_of("D")==anchor[0] && index_of("U_")==anchor[1]);
        for (auto [k,a,i]:single_rules) {
            if (right) swap(a,i);
            use[a].emplace_back(k,i);
        }
    }
};

// For each of the six possible joint scores on the outer graph, the
// best credit for two inner fields, before adding that joint score.
struct Source {
    const Price &c;
    array<Table,N-S> h;
    Source(const Wires &w,const Price &z):c(z) {
        for (int m=0;m<N-S;++m) {
            auto [a,b]=slots[m];
            for (auto &r:h[m]) r.fill(missing);
            for (auto [k,i]:w.use[a]) for (auto [l,j]:w.use[b]) {
                int y=c.total(k,l);
                h[m][i][j]=max(h[m][i][j],y);
                h[m][j][i]=max(h[m][j][i],y);
            }
        }
    }
};

struct Bridge {
    int t;
    bool right;
    vector<Triple> rules;
    array<Line,2> a;
    vector<pair<int,int>> stronger;

    // M(T,V) by default. The same calculation also works for M(V,T)
    // after swapping the input indices and changing the output bit.
    explicit Bridge(const Profile &p,bool r=false):t(p.t),right(r) {
        Table tab;
        for (auto &r:tab) r.fill(missing);
        for (int i=0;i<N;++i)
            assert(p.v[i]==missing || (-32<=p.v[i] && p.v[i]<=24));
        for (auto [k,s,j]:single_rules) {
            if (right) swap(s,j);
            tab[k][j]=max(tab[k][j],p.v[s]);
        }
        for (int i=0;i<S;++i) for (int j=0;j<S;++j) if (tab[i][j]!=missing)
            rules.push_back({i,j,tab[i][j]});
        for (int k:{0,1}) a[k]=tab[anchor[k]];
        for (int k=0;k<N-S;++k) {
            auto [r,s]=slots[k];
            if (p.v[k+S]>p.total(r,s)) stronger.emplace_back(k,p.v[k+S]);
        }
    }

    int output(int b) const { return right?b*(1-t):t*(1-b); }

    Price apply(const Source &src,int b) const {
        Line u,x,y;
        u.fill(missing);
        x.fill(missing);
        y.fill(missing);
        const auto &c=src.c;
        assert(output(b)==c.t);
        for (auto [k,i,f]:rules) {
            u[i]=max(u[i],c.d[k]+f);
            x[i]=max(x[i],c.h[0][k]+f);
            y[i]=max(y[i],c.h[1][k]+f);
        }
        Table v;
        auto calc=[&](int i,int j) {
            int h=max({u[i]+u[j],x[i]+a[0][j],a[0][i]+x[j],
                       y[i]+a[1][j],a[1][i]+y[j]});
            for (auto [m,s]:stronger) h=max(h,src.h[m][i][j]+s);
            v[i][j]=v[j][i]=h;
        };
        for (int i=0;i<S;++i) calc(i,i);
        for (int i=1;i<S;i+=2) calc(i-1,i);
        for (int i:{anchor[0],anchor[1]-1,anchor[1]})
            for (int j=0;j<S;++j) calc(i,j);
        return Price::compress(v,b,5*t*b);
    }
};

struct Certificate {
    Prices prices;
    int rounds=0;
    long products=0;

    explicit Certificate(const Rows &outer,bool right=false,
                         Prices start={Price::base(1),Price::base(0)}) {
        Wires w(right);
        vector<Bridge> maps;
        for (const auto &t:outer) maps.emplace_back(t,right);
        assert(!start.empty());
        prices=start;
        Prices added=prices;
        while (!added.empty()) {
            Prices next=prices;
            for (const auto &p:added) {
                Source src(w,p);
                for (const auto &m:maps) for (int b:{0,1})
                    if (m.output(b)==p.t) insert_price(next,m.apply(src,b));
            }
            added.clear();
            for (const auto &p:next) if (!covers_price(prices,p)) added.push_back(p);
            prices.swap(next);
            ++rounds;
        }
        // Check the resulting certificate from scratch, without insertions.
        for (const auto &p:start) assert(covers_price(prices,p));
        for (const auto &p:prices) {
            Source src(w,p);
            for (const auto &m:maps) for (int b:{0,1}) if (m.output(b)==p.t) {
                ++products;
                assert(covers_price(prices,m.apply(src,b)));
            }
        }
    }

    void report() const {
        cout<<"rounds "<<rounds<<" prices "<<prices.size()
            <<" transitions "<<products<<endl;
    }

    bool accepts(const Profile &p) const {
        for (const auto &c:prices) if (!c.pass(p)) return false;
        return true;
    }
};
} // namespace rank29
} // namespace
