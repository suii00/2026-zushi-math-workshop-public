// Finite coverage and closure checks for ThetaContacts.md.
#include "rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"
#include "stem_groups.hpp"
#ifdef CHECK_RANK29_CACTUS
#include "Rank29Theta.hpp"
#endif

namespace {
struct Contacts : StemGroups {
    const Family &f,&d,&l,&both;
    Contacts(const ContactGraphs &g) : StemGroups(g.trees,g.low),
        f(g.cactus),d(g.theta),l(g.low),both(g.both) {}

    // A maximal contact q lies outside the theta graph. Its descendant
    // subtree is Q; q has one edge into the rest S of the theta graph.
    void first() {
        Family via[3][2],left[3],primary[3][2][2],arms[3];
        for (const auto &q:trees) {
            add_ac(arms[kind(q)],reserve(q));
            for (const auto &s:d) {
                auto w=merge_at_root(q,s);
                add_ac(via[kind(q)][w.t],w);
            }
        }
        for (const auto &p:f) for (const auto &v:d) {
            auto z=merge_at_root(p,v);
            add_ac(left[kind(p)],z);
            for (int a=0;a<=z.t;++a)
                add_ac(primary[kind(p)][v.t][a],lift_B(z,z.t-a));
        }
        for (int i:{0,1,2}) for (int h:{0,1}) for (int a:{0,1}) {
            auto raw=unresolved(primary[i][h][a]);
            if (raw.empty()) continue;
            for (int j:{0,1,2}) if (j || !h) {
                // Every maximal q is a bare leaf, or one of these cuts works.
                if (h && j==2 && i!=1) continue;
                Family alternate;
                for (const auto &p:f) if (kind(p)==i) for (const auto &z:via[j][h]) {
                    auto w=merge_at_root(p,z);
                    assert(w.t>=a);
                    add_ac(alternate,lift_B(w,w.t-a));
                }
                auto rem=refine(raw,alternate);
                if (rem.empty()) continue;
                for (int count:{2,3}) {
#ifdef CHECK_PRIVATE_ARM
                    // A singleton P and only two contacts have total rank
                    // three. This case is already in the base family.
                    if (i==2 && count==2) continue;
#endif
                    if (count==3 && a && j==2 && i==2) continue;
                    Family second;
                    for (const auto &r:(count==2?left[i]:l)) if (r.t*(1-h)==a)
                        for (const auto &q:arms[j]) {
                            auto z=shift_v(merge_at_root(r,q),q.t*(1-r.t)*(1-h));
                            z.t=a;
                            add_ac(second,z);
                        }
                    auto pending=refine(rem,second);
#ifdef CHECK_RANK29_CACTUS
                    if (!pending.empty()) {
                        assert(i==2 && !h && !a && j==2 && count==3);
                        rank29::LeafRecut(pending,trees,f,both,l).run();
                        pending.clear();
                    }
#endif
                    cout<<"first "<<i<<" "<<h<<" "<<a<<" "<<j<<" "<<count
                        <<" rem "<<rem.size()<<" unresolved "<<pending.size()<<endl;
                    assert(pending.empty());
                }
            }
        }
    }
    Family mandatory_arm(const Family &side) {
        Family arms,rows;
        for (const auto &y:trees) if (y.t) add_ac(arms,merge_at_root(leaf(),reserve(y)));
        for (const auto &r:side) if (r.t) for (const auto &a:arms)
            add_ac(rows,merge_at_root(r,a));
        return rows;
    }

    // A bare leaf q, with p required. Retain the other two contacts.
    void mandatory() {
        Family left,paid,root;
        for (const auto &s:both) if (!s.t) add_ac(left,merge_at_root(leaf(),s));
        for (const auto &u:trees) add_ac(paid,reserve(u));
        for (const auto &r:left) for (const auto &u:paid) {
            auto z=merge_at_root(r,u);
            z.t=1;
            add_ac(root,z);
        }
        auto rem=unresolved(mandatory_arm(root));
        auto final=refine(rem,mandatory_arm(l));
        cout<<"mandatory "<<rem.size()<<" unresolved "<<final.size()<<endl;
        assert(final.empty());
    }

    // For a bare leaf q with neighbor y, cut on the other side of y.
    Profile beyond(const Profile &r,const Profile &y) {
        auto z=merge_at_root(r,merge_at_root(leaf(),lift_B(y,y.t)));
        if (covered(z)) return z;
        auto cheap=drop_full(merge_at_root(r,merge_at_root(leaf(),one_step(y))));
        return max_v(z,cheap,0);
    }

    void finish(const Family &side,string label) {
        Family bad;
        for (const auto &r:side) for (const auto &y:trees) {
            auto z=beyond(r,y);
            if (!accept(z)) add_ac(bad,z);
        }
        cout<<label<<" side "<<side.size()<<" unresolved "<<bad.size()<<endl;
        assert(bad.empty());
    }
    void twins() {
        static Twin pair;
        Family halves,rows;
        for (const auto &z:d) add_ac(halves,pair(z));
        for (const auto &p:trees) for (const auto &q:halves)
            add_ac(rows,lift_B(merge_at_root(p,q),0));
        auto bad=unresolved(rows);
        cout<<"twins "<<rows.size()<<" unresolved "<<bad.size()<<endl;
        assert(bad.empty());
    }

    void multiple() {
        Family side,plain,repaired;
        for (const auto &s:both) if (!s.t) add_ac(side,merge_at_root(leaf(),s));
        for (const auto &p:f) if (kind(p)!=1) for (const auto &v:side) {
            auto z=merge_at_root(p,v);
            assert(!z.t);
            add_ac(plain,z);
            add_ac(repaired,lift_B(z,0));
        }
        finish(plain,"distinct direct");
        finish(repaired,"distinct repair");
    }
    // All three contacts lie on one chain with q at its lower end.
    void chain() {
        Family all,inner,u,adjacent;
        for (const auto &z:l) if (z.t) add_ac(all,z);
        Family arms,root;
        for (const auto &y:trees) add_ac(arms,merge_at_root(leaf(),lift_B(y,y.t)));
        for (const auto &r:all) for (const auto &a:arms) add_ac(root,merge_at_root(r,a));
        auto rem=unresolved(root);
        cout<<"chain positive unresolved "<<rem.size()<<endl;
        assert(rem.empty());
        for (const auto &v:d) for (const auto &q:trees) add_ac(inner,merge_at_root(q,v));
        for (const auto &p:trees) if (kind(p)!=1) {
            for (const auto &w:inner) {
                auto z=merge_at_root(p,w);
                add_ac(u,lift_B(z,z.t));
            }
            for (const auto &v:d) {
                auto z=merge_at_root(p,v);
                if (!z.t) add_ac(adjacent,z);
            }
        }
        finish(u,"chain upper");
        Family bad;
        for (const auto &r:adjacent) for (const auto &y:trees) {
            auto z=beyond(r,y);if (covered(z)) continue;
            auto a=merge_at_root(merge_at_root(r,reserve(y)),leaf());
            auto b=merge_at_root(merge_at_root(r,leaf()),reserve(y));
            auto w=max_v(z,shift_v(max_v(a,b,0),y.t),0);
            if (!accept(w)) add_ac(bad,w);
        }
        cout<<"adjacent "<<adjacent.size()<<" unresolved "<<bad.size()<<endl;
        assert(bad.empty());
    }
    void run() {
        mandatory();
        twins();
        multiple();
        chain();
        first();
        cout<<"pass "<<frozen<<" total "<<basis.size()<<" extra "<<extra.size()<<endl;
    }
};
}
int main(int argc,char**argv) {
    assert(argc==3);
    build_rules();ContactGraphs g;
    ifstream a(argv[1]),b(argv[2]);
    g.read(a,b);positive_limit=12;
    Contacts v(g);
    v.run();v.freeze();v.run();
}
