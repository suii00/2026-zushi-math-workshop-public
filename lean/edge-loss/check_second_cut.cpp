// SecondCut.md. Pass the prices first through the attached tree, and
// then through a private neighbour of the first compulsory vertex.
#define CHECK_SECOND_CUT
#include "check_two_step_parent.cpp"

namespace {
P left_price(const P &q,const P &c) {
    // The left vertex is compulsory. As in price(), the output bit is zero
    // and never used for a graph-theoretic inference.
    P d;
    for (auto [k,i,j]:single_rules) if (q.v[j]!=missing && c.v[k]!=missing)
        d.v[i]=max(d.v[i],c.v[k]+q.v[j]+5*q.t);
    for (auto [k,a,b,r,s]:double_rules) if (q.total(r,s)!=missing && c.v[k]!=missing) {
        int z=(k<S?2:1)*c.v[k]+q.total(r,s)+10*q.t;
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

#ifndef CHECK_NEXT_CONTACT
void test(const TwinInput &g,const F &costs,int j) {
    F side,rows,hard;
    for (const auto &q:g.at(j)) if (q.t) add_ac(side,reserve(q));
    for (const auto &q:side) for (const auto &c:costs) add_ac(rows,left_price(q,c));
    for (const auto &q:side) for (const auto &c:costs) assert(covers(rows,left_price(q,c)));
    int r=4-j;
    for (const auto &c:rows) for (const auto &p:g.at(r))
        if (p.t && large(p) && !reaches(p,c)) {
            hard.push_back(c);
            break;
        }
    cout<<"rank "<<j<<" rows "<<rows.size()<<" second cut "<<hard.size()<<endl;
    const auto check=[&](const P &z) {
        for (const auto &c:hard) assert(reaches(z,c));
    };
    long bridges=0,cuts=0;
    for (int k=0;k<=r;++k)
        for (const auto &a:g.at(r-k)) if (a.t && large(a))
            for (const auto &b:g.at(k)) if (!b.t) {
                ++bridges;
                check(M(a,b));
            }
    for (int k:{0,1}) {
        F right;
        for (const auto &b:g.at(k)) if (large(b)) add_ac(right,reserve(b));
        for (const auto &a:g.at(r-1-k)) if (a.t && large(a))
            for (const auto &b:right) {
                ++cuts;
                check(M(a,b));
            }
    }
    cout<<"bridges "<<bridges<<" nontrivial cuts "<<cuts<<endl;
}

// z,w are single-vertex private parts, even after deleting the other.
// Here at least one of the two has at most one neighbour in A-y.
void twins(const TwinInput &g,const Sweep &sweep) {
    auto e=leaf();
    long count=0;
    for (const auto &p:g.three) if (p.t) {
        assert(large(p));
        auto together=shift_v(M(M(p,e),e),-1);
        auto separate=obligatory(obligatory(p,e),e);
        ++count;
        assert(sweep.all(max_v(together,separate,1)));
    }
    cout<<"together "<<count<<endl;
}

// When both have two neighbours inside, A is unicyclic. Rebuild A
// before adjoining z and w with two separate conflict repairs.
void cycle_case(const TwinInput &g,const Sweep &sweep) {
    auto e=leaf();
    long inner=0,outer=0,branch=0,plain=0;
    auto check=[&](const P &p) {
        assert(p.t && large(p));
        assert(sweep.all(obligatory(obligatory(p,e),e)));
    };
    for (int i:{0,1}) for (const auto &p:g.at(i)) if (!i || large(p))
        for (const auto &q:g.at(1-i)) if (i || large(q)) {
            auto r=M(p,q);
            if (r.t && large(p)) { ++inner; check(r); }
            if (!r.t && large(q)) { ++outer; check(M(e,r)); }
        }
    for (const auto &p:g.zero) for (const auto &q:g.zero) {
        if (large(p) && p.t && large(q)) {
            ++inner;
            check(obligatory(p,q));
        }
        if (!p.t && large(q)) {
            ++branch;
            check(M(e,lift_B(M(p,q),0)));
        }
        auto h=M(e,M(p,q));
        ++plain;
        check(M(e,lift_B(h,h.t)));
    }
    cout<<"rebuild "<<inner<<" "<<outer<<" "<<branch<<" "<<plain<<endl;
}
#endif
} // namespace

#ifndef CHECK_NEXT_CONTACT
int main(int argc,char **argv) {
    assert(argc==2);
    TwinInput g(argv[1]);
    Sweep sweep(g);
    twins(g,sweep);
    cycle_case(g,sweep);
    test(g,sweep.costs,1);
    test(g,sweep.costs,0);
}
#endif
