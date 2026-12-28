// NextContact.md. A compulsory degree-two vertex in the core.
#define CHECK_NEXT_CONTACT
#include "check_second_cut.cpp"

namespace {
constexpr Credits bare={
    1,1,1,1,6,6,-14,-14,-9,-9,-9,-9,1,1,1,1,6,6,1,1,-39,-39,-34,-34,
    -14,-14,-19,-19,-4,6,-9,-9,1,1};
constexpr Credits star={
    3,3,3,3,3,8,-12,-12,-7,-7,-7,-7,3,3,-2,-2,8,8,3,3,-37,-37,-32,-32,
    -12,-12,-17,-17,-2,3,-7,-7,3,3};
constexpr Credits leaves={
    -3,2,2,2,-8,2,-23,-23,2,2,-3,-3,2,7,-8,-8,2,2,-3,-3,-63,-63,-68,-68,
    -38,-38,-43,-43,-23,-3,-28,-28,-3,-3};

// Move a price to the right through a single vertex on the left.
// The compulsory-bit contribution is accounted for separately.
P advance_price(const P &c) {
    const auto e=leaf();
    P d;
    for (auto [k,j,i]:single_rules) if (e.v[j]!=missing && c.v[k]!=missing)
        d.v[i]=max(d.v[i],c.v[k]+e.v[j]);
    for (auto [k,r,s,a,b]:double_rules) if (e.total(r,s)!=missing && c.v[k]!=missing) {
        int z=(k<S?2:1)*c.v[k]+e.total(r,s);
        if (b<0) d.v[a]=max(d.v[a],z);
        else if (a==b) d.v[a]=max(d.v[a],(z+(z>0))/2);
    }
    for (int i=0;i<S;i+=2) d.v[i+1]=max(d.v[i+1],d.v[i]);
    for (int i=S;i<N;++i) {
        auto [a,b]=slots[i-S];
        d.v[i]=max(d.v[i],d.total(a,b));
    }
    return d;
}

struct Contacts {
    const TwinInput &g;
    const P e=leaf();
    explicit Contacts(const TwinInput &data) : g(data) {}

    // All bridges incident to the root with a nonsingleton left side.
    // t is the bit of the entire product. It fixes the permitted right bits.
    void bridge(const F &costs,int t,int threshold) const {
        long n=0;
        for (int k=0;k<=4;++k) for (int bit=t;bit<=1;++bit) {
            F prices;
            for (const auto &q:g.at(4-k)) if (bit*(1-q.t)==t) {
                P u=q;
                u.t*=bit;
                for (const auto &c:costs) add_ac(prices,left_price(u,c));
            }
            for (const auto &p:g.at(k)) if (large(p) && p.t==bit)
                for (const auto &c:prices) {
                    ++n;
                    assert(reaches(p,c,threshold));
                }
        }
        cout<<"bridge "<<t<<" tests "<<n<<endl;
    }

    void first(const F &costs,int j) const {
        F all,hard;
        for (const auto &q:g.at(j)) if (q.t) for (const auto &c:costs)
            add_ac(all,advance_price(left_price(reserve(q),c)));
        for (const auto &h:all) for (const auto &p:g.at(4-j))
            if (!p.t && !reaches(p,h)) {
                hard.push_back(h);
                break;
            }
        cout<<"side "<<j<<" prices "<<all.size()<<" hard "<<hard.size()<<endl;
        if (j) assert(hard.empty());
        else bridge(hard,0,0);
    }

    P last(const P &t) const {
        return advance_price(advance_price(left_price(reserve(e),price(t))));
    }

    void trees() const {
        F hard,exceptions;
        for (const auto &t:g.zero) {
            auto h=last(t);
            for (const auto &p:g.four) if (p.t && !reaches(p,h,-5)) {
                assert(!large(t) || &t==&g.zero[3]);
                if (large(t)) exceptions.push_back(p);
                add_ac(hard,h);
            }
        }
        auto works=[&](const P &t) {
            auto h=last(t);
            for (const auto &p:exceptions) if (!reaches(p,h,-5)) return false;
            return true;
        };
        long count=0;
        for (const auto &a:g.zero) for (const auto &b:g.zero) {
            auto t=M(a,b);
            if (!weaker(g.zero[3],t) || works(t)) continue;
            assert(&a==&g.zero[1] && !large(b));
            for (const auto &u:g.zero) for (const auto &v:g.zero) {
                auto x=M(u,v);
                if (!weaker(a,x) || works(M(x,e))) continue;
                ++count;
                assert(!large(u) && !large(v));
            }
        }
        cout<<"tree prices "<<hard.size()<<" exceptions "<<exceptions.size()
            <<" stars "<<count<<endl;
        bridge(hard,1,-5);
    }

    void small_side(const P &c) const {
        // Rebuild a mandatory rooted graph of rank at most one.
        auto check=[&](const P &p) { assert(p.t && reaches(p,c,-5)); };
        for (int i:{0,1}) for (const auto &a:g.at(i)) for (const auto &b:g.at(1-i)) {
            auto z=M(a,b);
            if (z.t && large(a)) check(z);
            if (!z.t) check(M(e,z));
        }
        for (const auto &a:g.zero) if (large(a)) {
            auto z=M(e,a);
            check(M(e,lift_B(z,z.t)));
            if (a.t) for (const auto &b:g.zero) check(obligatory(a,b));
        }
    }

    void split() const {
        long pairs=0,redo=0;
        for (int k=0;k<=3;++k) for (const auto &q:g.at(k)) if (large(q) && q.t)
            for (int t:{0,3}) {
                auto h=left_price(M(e,reserve(q)),price(g.zero[t]));
                auto c=advance_price(advance_price(h));
                for (const auto &p:g.at(3-k)) if (large(p) && p.t) {
                    ++pairs;
                    if (reaches(p,c,-5)) continue;
                    assert(k==2);
                    ++redo;
                    small_side(c);
                }
            }
        cout<<"split "<<pairs<<" rebuilt "<<redo<<endl;
    }

    void outside() const {
        long count=0;
        auto test=[&](const P &p,const Credits &c) {
            for (int i=0;i<5;++i) {
                ++count;
                assert(bound(p,c,i)>=0);
            }
        };
        for (const auto &p:g.three) if (p.t) test(p,bare);
        for (const auto &p:g.four) test(p,p.t?star:leaves);
        cout<<"outside "<<count<<endl;
    }
};
} // namespace

int main(int argc,char **argv) {
    assert(argc==2);
    TwinInput g(argv[1]);
    Sweep sweep(g);
    Contacts proof(g);
    proof.first(sweep.costs,1);
    proof.first(sweep.costs,0);
    proof.trees();
    proof.split();
    proof.outside();
}
