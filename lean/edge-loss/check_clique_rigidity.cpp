#define CHECK_CLIQUE_RIGIDITY
#include "check_clique_links.cpp"

namespace {
using Fn = int(*)(const Table&);
const Table e=leaf(true), b=leaf(false);
Table tip;
Table arms(int k,Table r=e) {
    while (k-->0) r=add(r,tip);
    return r;
}
int test_q(const Table& a) {return score(add(e,add(b,add(e,add(a,e)))));}
int test_t(const Table& t) {return test_q(add(b,t));}
int test_b1(const Table& a) {return test_t(add(a,e));}
int test_h1(const Table& h) {return test_b1(add(b,h));}
int test_t2(const Table& t) {return test_h1(add(e,t));}
int test_b2(const Table& a) {return test_t2(add(a,e));}
int test_h2(const Table& h) {return test_b2(add(b,h));}

void check_extra_edges(){
    Table h=arms(2);
    Table d=h;
    d[1]=0; // An extra D procedure ending in two pegs.
    auto reroot=add(e,add(b,arms(1)));
    auto fused=add(arms(1),add(tip,reroot));
    auto through_r=add(e,add(tip,arms(1)));
    Bag seen;
    Table x=b;
    while (!covered(seen,x)) {
        assert(test_q(add(x,d))>0);
        assert(test_q(add(x,fused))>0);
        assert(score(add(e,add(b,add(e,add(x,through_r)))))>0);
        seen.insert(x);
        x=add(x,h);
    }
    for (const auto& y:seen) assert(covered(seen,add(y,h)));
    assert(covered(seen,b));
    cout << "other arms " << seen.size() << " cases 3" << '\n';
}

struct Check {
    Family f=find_family();
    vector<Table> larger;
    Check() {
        verify(f);
        Cliques cl;
        int r=cl.label(e);
        auto R=cl.remainders(f[A]);
        for (const auto& x:f[A]) for (auto y:R) if (!y.empty()) {
            y.push_back(r);
            y.insert(y.begin(),cl.label(x));
            larger.push_back(cl.combine(y));
        }
    }
    template<class Cost> void must_be_tip(Cost value){
        for (const auto& t:larger) assert(value(t)>0);
        for (const auto& a:f[A]) for (int k:{T,H}) for (const auto& v:f[k])
            assert(value(add(add(a,v),e))>0);
    }
    template<class Cost> void must_be_arm(Cost value, int n) {
        assert(n>=1 && n<=3);
        // Every child can be put last and hence admits tip as a lower bound.
        for (const auto& h:f[H]) for (const auto& t:f[T])
            if (value(add(h,t))<=0) assert(t==tip);
        for (int i=0;i<n;i++) assert(value(arms(i))>0);
        for (const auto& h:f[H]) assert(value(arms(n+1,h))>0);
        auto prev=arms(n-1);
        must_be_tip([&](const Table& t){return value(add(prev,t));});
    }
    void only_one(int a, int c, Fn value){
        Table accepted{};
        bool found=false;
        for (const auto& x:f[a]) assert(value(x)>=0);
        for (const auto& x:f[a]) for(int y:{T,H}) if (a==A || y==T)
            for (const auto& t:f[y]) if(value(add(x,t))<=0){
                assert(y==c);
                if(found) assert(accepted==t);
                accepted=t;
                found=true;
            }
        assert(found && value(a==A?b:e)>0);
        for (const auto& x:f[a])assert(value(add(add(x,accepted),accepted))>0);
    }
    void check() {
        // A T-child must be unique and have the indicated descendants.
        for (const auto& x:f[A]) for (int y:{T,H}) for (const auto& v:f[y]) for(const auto& t:f[T]) {
            assert(test_q(add(add(x,t),v))>0 || test_q(add(add(x,v),t))>0);
        }
        for (const auto& t:larger) assert(test_t(t)>0 && test_t2(t)>0);
        only_one(A,H,test_b1);
        only_one(H,T,test_h1);
        only_one(A,H,test_b2);
        must_be_arm(test_h2,2);

        // H children of q. For any prefix in A identify the only possible length.
        int prefixes=0;
        for (const auto& a:f[A]) {
            auto value=[&](const Table& v){return test_q(add(a,v));};
            if (all_of(f[H].begin(),f[H].end(),[&](const Table& h){return value(h)>0;})) continue;
            int n=1;
            while (n<=3 && value(arms(n))>0) ++n;
            must_be_arm(value,n);
            ++prefixes;
        }
        for (int i=1;i<=3;i++) {
            if(i!=2)assert(test_q(add(b,arms(i)))>0);
            for(int j=1;j<=3;j++)if(i+j!=4)
                for(const auto& x:f[A])assert(test_q(add(add(x,arms(i)),arms(j)))>0 ||
                                                test_q(add(add(x,arms(j)),arms(i)))>0);
        }
        cout << "larger cliques " << larger.size() << " arm prefixes " << prefixes << '\n';
    }
};
}

int main(){
    build_rules();
    build_pairs();
    tip=add(b,e);
    Check cert;
    cert.check();
    check_extra_edges();
}
