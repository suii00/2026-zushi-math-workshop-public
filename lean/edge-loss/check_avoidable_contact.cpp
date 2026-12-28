// AvoidableContact.md. Charge for the terminal conflict at y first.
#define CHECK_NEXT_CONTACT
#include "check_second_cut.cpp"

namespace {
P paid(P c) {
    for (int i=0;i<S;i+=2) {
        c.v[i+1]=max(c.v[i+1],c.v[i]);
        if (c.v[i]!=missing) c.v[i]-=10;
    }
    for (int i=S;i<N;++i) {
        auto [a,b]=slots[i-S];
        if (c.v[i]!=missing) c.v[i]-=10*((a%2==0)+(b%2==0));
        c.v[i]=max(c.v[i],c.total(a,b));
    }
    return c;
}
} // namespace

int main(int argc,char **argv) {
    assert(argc==2);
    TwinInput g(argv[1]);
    Sweep sweep(g);
    F costs;
    for (const auto &c:sweep.costs) add_ac(costs,paid(c));
    long count=0;
    for (const auto &q:g.three) if (q.t) {
        ++count;
        assert(sweep.all(reserve(M(leaf(),q))));
    }
    cout<<"single "<<count<<" paid "<<costs.size()<<endl;
    for (int k=0;k<=4;++k) {
        long n=0;
        for (int t:{0,1}) {
            F rows;
            for (const auto &q:g.at(4-k)) if (q.t && large(q)) {
                auto u=q;
                u.t=t; // t_P * t_Q
                for (const auto &c:costs) add_ac(rows,left_price(u,c));
            }
            for (const auto &p:g.at(k)) if (p.t==t && large(p))
                for (const auto &c:rows) {
                    ++n;
                    assert(reaches(p,c));
                }
        }
        cout<<"left "<<k<<" tests "<<n<<endl;
#ifdef CHECK_DIRECT_CONTACT
        long direct=0;
        for (const auto &p:g.at(k)) if (large(p))
            for (const auto &q:g.at(4-k)) if (q.t && large(q)) {
                ++direct;
                assert(sweep.all(reserve(M(p,q))));
            }
        cout<<"direct "<<k<<" pairs "<<direct<<endl;
#endif
    }
    long bridges=0,cuts=0;
    const auto check=[&](const P &u) {
        assert(u.t && sweep.all(reserve(M(leaf(),u))));
    };
    for (int k=0;k<=4;++k) for (const auto &p:g.at(k)) if (large(p) && p.t) {
        for (const auto &q:g.at(4-k)) if (!q.t) {
            ++bridges;
            check(M(p,q));
        }
        if (k<=1) for (const auto &q:g.at(3-k)) {
            ++cuts;
            check(obligatory(p,q));
        }
    }
    cout<<"interior bridges "<<bridges<<" cuts "<<cuts<<endl;
}
