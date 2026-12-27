// Direct enumeration for RestrictedMatching.md, independent of the reduction
// to Gallai-Edmonds. Compile with assertions, C++20.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error Keep assertions enabled
#endif

namespace {
using namespace std;
using Mask = uint64_t;
constexpr int B = 64;
int count_bits(int x) { return popcount(unsigned(x)); }
Mask one(int x) { return Mask(1)<<x; }
struct Matching {
    int covered;
    array<int,3> edges;
    int inside(int p) const {
        int k=0;
        for (int e:edges) if (e && (e&p)==e) ++k;
        return k;
    }
};
struct Opt {
    int left=7, possible=0;
    Mask family=0;
    void add(int u) {
        int k=count_bits(u);
        if (k<left) { left=k; possible=0; family=0; }
        if (k==left) { possible|=u; family|=one(u); }
    }
};

long long boards,pairs,positive,blossoms,triples,strictly_more,ke_pairs;
struct Check {
    int all;
    int near[B]{}, odd[B]{}, alpha[B]{}, core[B]{};
    bool perfect[B]{};
    vector<int> parts[B];
    Opt opt[B][B];
    vector<Matching> match;
    int nu=0;

    void make(int free,Matching m) {
        if (!free) { match.push_back(m); return; }
        int b=free&-free;
        free^=b;
        make(free,m);
        for (int f=near[b]&free; f; f&=f-1) {
            int c=f&-f;
            auto add=m;
            add.edges[count_bits(m.covered)/2]=b|c;
            add.covered|=b|c;
            make(free^c,add);
        }
    }
    void setup(int n,int g) {
        all=(1<<n)-1;
        for (int i=0;i<n;i++) for (int j=0;j<i;j++,g>>=1)
            if (g&1) { near[1<<i]|=1<<j; near[1<<j]|=1<<i; }
        make(all,{});
        for (auto m:match) {
            perfect[m.covered]=true;
            nu=max(nu,count_bits(m.covered)/2);
        }
        for (int z=0;z<=all;z++) {
            near[z]=near[z&(z-1)]|near[z&-z];
            int w=z;
            while (w) {
                int c=w&-w;
                for (;;) {
                    int more=c|(near[c]&w);
                    if (more==c) break;
                    c=more;
                }
                parts[z].push_back(c);
                odd[z]+=count_bits(c)%2;
                w^=c;
            }
            for (int y=z;;y=(y-1)&z) {
                if (!(y&near[y])) {
                    if (count_bits(y)>alpha[z]) {
                        alpha[z]=count_bits(y);
                        core[z]=y;
                    }
                    if (count_bits(y)==alpha[z]) core[z]&=y;
                }
                for (auto m:match) if (!(m.covered&~z))
                    opt[z][y].add(y&~m.covered);
                if (!y) break;
            }
        }
    }

    // Directly list the predicted sets, assigning each boundary vertex
    // to a distinct component and exposing one vertex of each other part.
    Mask assignments(int a,int r) {
        if (a==0) {
            if (!r) return one(0);
            int block=parts[r].front();
            auto s=assignments(0,r^block);
            Mask f=0;
            for (int b=block;b;b&=b-1) f|=s<<(b&-b);
            return f;
        }
        int b=a&-a;
        Mask f=0;
        for (int c:parts[r]) if (c&near[b]) f|=assignments(a^b,r^c);
        return f;
    }
    void check(int p) {
        auto bound=opt[all][p];
        int r=bound.possible;
        int a=near[r]&~r;
        int c=int(parts[r].size());
        int k=bound.left;
        ++pairs;
        positive+=k>0;
        int best=-1;
        Opt lex;
        for (auto m:match) if (count_bits(m.covered)==2*nu) {
            int e=m.inside(p);
            if (e>best) { best=e; lex=Opt(); }
            if (e==best) lex.add(p&~m.covered);
        }
        assert(lex.family==bound.family);
        assert(k==c-count_bits(a));
        assert(assignments(a,r)==bound.family);
        int least=all;
        for (int x=p;;x=(x-1)&p) {
            int d=odd[x]-count_bits(near[x]&~x);
            assert(d<=k);
            if (d==k) least&=x;
            if (!x) break;
        }
        assert(r==least);
        for (int part:parts[r]) for (int j=part;j;j&=j-1)
            assert(perfect[part^(j&-j)]);
        for (int t=a;t;t=(t-1)&a) {
            int b=0;
            for (int part:parts[r]) b+=bool(near[t]&part);
            assert(b>count_bits(t));
        }
        bool independent=!(near[r]&r);
        blossoms+=!independent;
        if (alpha[all]+nu==count_bits(all)) {
            ++ke_pairs;
            assert(independent);
        }
        for (int z=r;;z=(z+1)|r) {
            int l=z&~(a|r);
            if (independent) assert((core[z]&r)==r);
            for (int y=z;;y=((y-r-1)&(z^r))|r) {
                auto f=opt[z][y], h=opt[l][y&l];
                assert(f.left==c-count_bits(z&a)+h.left);
                assert(f.possible==(r|h.possible));
                ++triples;
                strictly_more+=h.left!=0;
                if (y==r) break;
            }
            if (z==all) break;
        }
    }
};
}
int main() {
    for (int n=0;n<=6;n++) {
        for (int g=0;g<(1<<(n*(n-1)/2));g++) {
            ++boards;
            Check test;
            test.setup(n,g);
            for (int p=0;p<=test.all;p++) test.check(p);
        }
    }
    cout<<"graphs "<<boards<<" pairs "<<pairs<<" positive "<<positive
        <<" nonsingleton "<<blossoms<<" KE "<<ke_pairs<<'\n'
        <<"restrictions "<<triples<<" with extra loss "<<strictly_more<<'\n';
}
