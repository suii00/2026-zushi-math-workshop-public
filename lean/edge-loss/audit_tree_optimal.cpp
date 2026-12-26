// A standalone verifier consuming the raw inequalities audited by audit_tree_rules.py.
// No search, no calls to the original code, no truncation.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error "Assertions are required for this verifier."
#endif

using namespace std;
constexpr int S=38, N=44, absent=-100000;
using Vector=array<int,N>;
struct Label { int forced,one; Vector v; };
struct Rule { int out,l1,l2,r1,r2; };
constexpr array<array<int,2>,6> sums{{
    {2,5},{2,14},{2,29},{5,8},{5,10},{5,11}
}};
vector<Rule> rules;
vector<Label> stars,trees;
void read_all() {
    char c;
    while(cin>>c) {
        if (c=='A'||c=='T') {
            Label q{};
            cin>>q.forced>>q.one;
            assert((q.forced==0 || q.forced==1) && (q.one==0 || q.one==1));
            for (int &u:q.v) {
                cin>>u;
                if (u==-1000)u=absent;
                else assert(-198<=u && u<=100);
            }
            (c=='A'?stars:trees).push_back(q);
        } else {
            Rule p{};
            if (c=='S') {
                cin>>p.out>>p.l1>>p.r1;
                p.l2=p.l1; p.r2=p.r1;
            } else {
                assert(c=='P');
                cin>>p.out>>p.l1>>p.l2>>p.r1>>p.r2;
            }
            auto ok=[](int a,int b) {
                return (0<=a && a<S && 0<=b && b<S) || (S<=a && a<N && b==-1);
            };
            assert(0<=p.out && p.out<N && ok(p.l1,p.l2) && ok(p.r1,p.r2));
            rules.push_back(p);
        }
        assert(cin);
    }
    assert(stars.size()==4 && trees.size()==1048 && rules.size()==1644);
}

// Every public rule has already been proved from four-bit projections.
// Sum two input values, or use a precomputed sum, before any rounding.
int two(const Vector& x,int a,int b) {
    return x[a]+(b<0?0:x[b]);
}
Label compose(const Label& u,const Label& v) {
    Label z{};
    // Independence deficit from the unconstrained sum: drop the root
    // on one side or the other. Forbidding the left root drops u.forced.
    int loss=min(u.forced,v.forced);
    z.forced=u.forced-loss;
    z.v.fill(absent);
    for (const auto& p:rules) {
        int r=two(u.v,p.l1,p.l2)+two(v.v,p.r1,p.r2);
        z.v[p.out]=max(z.v[p.out],r);
    }
    for (int i=0;i<N;i++) {
        int& x=z.v[i];
        if (x<-10000) x=absent;
        else {
            x+=62*loss;
            if (i<S) x=(x+2001)/2-1000; // ceil(x/2), as x >= -792
        }
    }
    for (int k=S;k<N;k++) {
        auto [i,j]=sums[k-S];
        if (z.v[i]!=absent && z.v[j]!=absent) z.v[k]=max(z.v[k],z.v[i]+z.v[j]);
    }
    return z;
}

bool covers(const vector<Label>& set,const Label& v) {
    for (const auto &p:set) {
        if (p.forced!=v.forced || p.one!=v.one) continue;
        int i=0;
        for (;i<N;i++) if (p.v[i]>v.v[i]) break;
        if (i==N) return true;
    }
    return false;
}

int main() {
    read_all();
    Label leaf{};
    leaf.one=leaf.forced=1;
    leaf.v.fill(absent);
    leaf.v[0]=leaf.v[6]=6;
    leaf.v[2]=leaf.v[3]=-25;
    assert(covers(stars,leaf));
    for (const auto& p:stars) {
        assert(covers(stars,compose(p,leaf)));
        assert(covers(trees,p));
    }
    int total=0;
    for (const auto& left:trees) for(const auto& right:trees) if (!right.one) {
        assert(covers(trees,compose(left,right)));
        ++total;
    }
    assert(total==1097256);
    cout<<"verified star seed, "<<stars.size()<<" stars, "<<total<<" ordered pairs\n";
}
