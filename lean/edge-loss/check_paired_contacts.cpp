// Multiple contacts after removing one marked vertex. See PairedContacts.md.
#include "rank_three_rows.hpp"
#define CHECK_CACTUS_LOCAL
#include "check_cactus_all.cpp"
#include "stem_groups.hpp"
#include "entry_groups.hpp"
#include "paired_contacts.hpp"

namespace {
struct Proof : PairedContacts {
    using PairedContacts::PairedContacts;

    // One retained piece x and two singleton marks. With two unconstrained
    // marks pay two jumps. With only one, and both other marks empty, a
    // single jump into q suffices if the final state of q is unrestricted.
    Profile three(const Profile &x) const {
        assert(!x.t);
        auto vac=drop_full(e);
        Profile best;
        for (int i=0;i<3;++i) {
            auto a=e,b=e;
            for (int j=0;j<3;++j) {
                a=attach(a,j==i?x:vac);
                b=attach(b,j==i?x:e);
            }
            best=max_v(best,max_v(a,shift_v(b,-2),1),1);
            for (int k=0;k<3;++k) if (k!=i) {
                auto w=e;
                for (int j=0;j<3;++j)
                    w=attach(w,j==i?drop_full(x):j==k?e:vac);
                w=shift_v(w,-1);
                for (int j=0;j<W;++j) w.v[2*j+1]=missing;
                for (int j=S;j<N;++j) w.v[j]=missing;
                best=max_v(best,w,1);
            }
        }
        return best;
    }
    Family seeds() const {
        auto optional=bits(f,0),large=large_rows(f);
        auto starts=initial({e});
        auto first=advance(starts,large);
        auto two=advance(first,f);
        auto three_arms=advance(advance(advance(starts,f),f),f);
        auto four=advance(advance(two,f),f);
        auto bare=join({e},types(f,1));
        auto short3=products(finish(two),optional,attach);
        auto bare3=apply_rows(bare,[&](const auto &x){return three(x);});
        auto short4=products(finish(three_arms),optional,attach);
        auto short5=products(finish(four),optional,attach);
        auto bare5=products(finish(advance(three_arms,f)),bare,attach);
        auto long_arms=initial(join({e},optional));
        for (int i=0;i<5;++i) long_arms=advance(long_arms,f);
        auto all=close(long_arms,f);
        for (const auto &u:long_arms) assert(contains_weaker(all,u));
        auto rest=finish(all);
        cout<<"contacts 3 "<<short3.size()<<' '<<bare3.size()
            <<" 4 "<<short4.size()<<" 5 "<<short5.size()<<' '<<bare5.size()
            <<" 6+ "<<rest.size()<<endl;
        cout<<"duos at five "<<long_arms.size()<<" closed "<<all.size()
            <<" products "<<all.size()*f.size()<<endl;
        Family h;
        for (auto rows:{&short3,&bare3,&short4,&short5,&bare5,&rest}) {
            assert(!rows->empty());
            for (const auto &z:*rows) {
                assert(z.t==1);
                add_ac(h,z);
            }
        }
        return h;
    }

    void run() {
        auto hs=seeds();
        auto inputs=from_h(f,hs);
        cout<<"H "<<hs.size()<<" G "<<inputs.size()<<endl;
        require_all(inputs,"search");
        freeze();
        for (const auto &h:hs) for (const auto &p:f) {
            auto z=merge_at_root(p,h);
            assert(z.t==0 && covered(lift_B(z,0)));
        }
        cout<<"checked "<<hs.size()*f.size()<<" entries"<<endl;
    }
};
}

int main() {
    ContactGraphs g;
    assert(check_cactus_all(g.cactus)==0);
    assert(g.cactus.size()==487);
    // Here both stem vertices and the starting family can use all cacti.
    g.trees=g.cactus;
    g.low=g.cactus;
    positive_limit=12;
    Proof(g).run();
}
