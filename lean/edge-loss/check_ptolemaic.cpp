// Ptolemaic.md. Generate the four families, then check all required
// products once more with insertion disabled.
#include "rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"
#include "clique_boundary.hpp"

namespace {
// The output of these tests is a lower bound, not an attainable target
// for each residue. Every actual board needs just the branch r=n mod 5.
Profile rounded(Profile z,int r) {
    for (int i=0;i<N;++i) if (z.v[i]!=missing)
        z.v[i]+=((i<S?r:2*r)-z.v[i]+1000)%5;
    for (int i=0;i<S;i+=2) z.v[i]=max(z.v[i],z.v[i+1]);
    z.normalize();
    return z;
}

struct Collection {
    Family rows,old;
    bool include(const Profile &z,bool fixed) {
        if (covers(rows,z)) return false;
        bool changed=false;
        for (int r=0;r<5;++r) {
            auto y=rounded(z,r);
            if (!covers(rows,y)) {
                assert(!fixed);
                changed=true;
                add_ac(rows,y);
            }
        }
        return changed;
    }
};

// At least one of four groups attains a nonnegative sum.
// At least one of five groups (two shared pairs) attains a positive sum.
int four(const Profile &z) {
    auto get=[&](const string &w){return z.v[index_of(w)];};
    return max({get("UL"),z.v[S+1],get("UCD")+get("DUC"),z.v[S]+get("UCL"),
                get("D")+get("U")+get("UCL")});
}
int five(const Profile &z) {
    auto get=[&](const string &w){return z.v[index_of(w)];};
    auto d=get("D"),u=get("U");
    return max({z.v[S+1],get("UCD")+get("DUC"),2*d+get("UCUC"),
                max(u+get("DL"),z.v[S+4])+get("UC"),
                max(d+u,z.v[S])+d+get("UCC")});
}

struct Proof {
    JointBoundary boundary;
    Collection clique,soft,prior,optional;
    size_t products=0;

    bool step(bool fixed) {
        bool changed=false;
        // Snapshot before adding to any family. In the verification
        // pass the two previous-generation arguments are ignored.
        auto c=clique.rows,h=soft.rows,p=prior.rows,q=optional.rows;
        auto all=c,previous=clique.old;
        for (const auto &z:h) add_ac(all,z);
        for (const auto &z:soft.old) add_ac(previous,z);
        auto scan=[&](const Family &a,const Family &b,
                      const Family &old_a,const Family &old_b,auto action) {
            vector<bool> active;
            for (const auto &y:b) active.push_back(fixed || !covers(old_b,y));
            for (const auto &x:a) {
                bool fresh=fixed || !covers(old_a,x);
                for (size_t j=0;j<b.size();++j) if (fresh || active[j]) action(x,b[j]);
            }
        };
        scan(c,all,clique.old,previous,[&](const Profile &x,const Profile &y) {
            auto z=merge_at_root(x,y);
            changed|=clique.include(z,fixed);
            changed|=prior.include(z,fixed);
            if (!y.t) changed|=optional.include(z,fixed);
            ++products;
        });
        scan(c,c,clique.old,clique.old,[&](const Profile &x,const Profile &y) {
            changed|=clique.include(boundary.join(x,y,5),fixed);
            ++products;
        });
        auto finish=[&](const Family &prefix,const Family &before,int bit) {
            scan(prefix,all,before,previous,[&](const Profile &x,const Profile &y) {
                if (y.t!=bit) return;
                changed|=soft.include(boundary.soft(x,y,5),fixed);
                ++products;
            });
        };
        finish(p,prior.old,1);
        finish(q,optional.old,0);
        if (!fixed) {
            clique.old=std::move(c);
            soft.old=std::move(h);
            prior.old=std::move(p);
            optional.old=std::move(q);
        }
        return changed;
    }
    void run() {
        positive_limit=12;
        clique.rows={leaf()};
        int rounds=0;
        while (step(false)) ++rounds;
        products=0;
        assert(covers(clique.rows,leaf()));
        assert(!step(true));
        int weak=0,strict=0;
        for (const auto &x:clique.rows) {
            assert(x.good1());
            if (x.v[0]!=missing) continue;
            assert(four(x)>=0 && five(x)>0);
            weak+=four(x)==0;
            strict+=five(x)==1;
        }
        cout<<"rounds "<<rounds<<" clique "<<clique.rows.size()<<" soft "<<soft.rows.size()
            <<" prior "<<prior.rows.size()<<" optional "<<optional.rows.size()<<endl;
        cout<<"products "<<products<<" weak zeros "<<weak<<" strict ones "<<strict<<endl;
    }
};
} // namespace

int main(int argc,char **argv) {
    assert(argc==2);
    build_rules();
    Proof proof;
    proof.run();
    ofstream out(argv[1]);
    assert(out);
    rank_three::write(out,proof.clique.rows);
    out.close();
    assert(out);
}
