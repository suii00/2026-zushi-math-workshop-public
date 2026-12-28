// Coverage and closure for MandatoryEntry.md.
#include "rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"
#include "stem_groups.hpp"
#include "root_patch.hpp"

namespace {
const RootPatch &four() {
    static RootPatch patch(4,0,{{0,1},{0,2},{2,3}},{3},1);
    return patch;
}
struct Mandatory : StemGroups {
    const Family &f,&d,&k,&l,&both;
    const Profile e=leaf();

    Mandatory(const ContactGraphs &g): StemGroups(g.trees,g.low),
        f(g.cactus),d(g.theta),k(g.small),l(g.low),both(g.both) {}

    void test(const Family &rows,const string &label) {
        auto left=unresolved(rows);
        cout<<label<<" rows "<<rows.size()<<" unresolved "<<left.size()<<endl;
        assert(left.empty());
    }

    Profile direct(const Profile &r,const Profile &arm) {
        assert(r.t);
        auto z=merge_at_root(r,arm);
        z.t=1;
        return z;
    }

    // P is not a singleton. Group Q and S by the two rank ranges.
    void decorated() {
        for (int mode:{0,1}) {
            Family left,arms,out;
            for (const auto &p:trees) if (kind(p)==1)
                for (const auto &v:(mode?both:l)) if (!v.t)
                    add_ac(left,merge_at_root(p,v));
            for (const auto &q:(mode?f:trees)) add_ac(arms,reserve(q));
            for (const auto &r:left) for (const auto &q:arms) add_ac(out,direct(r,q));
            test(out,"decorated "+to_string(mode));
        }
    }

    // P is a singleton. Combine three bounds only where necessary.
    void plain(int mode,int type) {
        const Family &s=mode?both:l;
        Family qs,arms,initial;
        for (const auto &q:(mode?f:trees)) if (kind(q)==type) {
            qs.push_back(q);
            add_ac(arms,reserve(q));
        }
        for (const auto &u:arms) for (const auto &v:s) if (!v.t) {
            auto x=merge_at_root(merge_at_root(e,u),v);
            auto y=merge_at_root(merge_at_root(e,v),u);
            add_ac(initial,max_v(x,y,1));
        }
        auto need=unresolved(initial);
        size_t before=need.size();
        if (!need.empty()) {
            Family via;
            for (const auto &q:qs) for (const auto &w:s) {
                auto z=merge_at_root(q,w);
                if (!mode && z.t) continue;
                if (mode) z=lift_B(z,z.t);
                add_ac(via,lift_B(merge_at_root(e,z),0));
            }
            need=refine(need,via);
        }
        size_t after=need.size();
#ifdef CHECK_PRIVATE_ARM
        if (mode && type==2 && !need.empty()) {
            // Here P=Q=e. Keep p-v and repair all q-S edges at the end.
            static RootPatch small(2,0,{{0,1}},{0},1);
            Family cuts;
            for (const auto &w:k) if (!w.t) {
                auto x=merge_at_root(merge_at_root(e,reserve(e)),w);
                auto y=merge_at_root(merge_at_root(e,w),reserve(e));
                add_ac(cuts,max_v(max_v(x,y,1),small.use(w,1,1),1));
            }
            auto old=need.size();
            need=refine(need,cuts);
            cout<<"small patch "<<old<<" via "<<cuts.size()<<" -> "<<need.size()<<endl;
        }
#endif
        if (!need.empty()) {
            Family last;
            for (const auto &w:l) if (!w.t)
                add_ac(last,lift_B(merge_at_root(e,w),0));
            need=refine(need,last);
        }
        cout<<"plain "<<mode<<" "<<type<<" rows "<<initial.size()
            <<" steps "<<before<<" "<<after<<" unresolved "<<need.size()<<endl;
        assert(need.empty());
    }

    // One contact is a leaf and the other side carries rank two or three.
    void high() {
        for (int mode:{1,2,3}) {
            Family inner,out;
            for (const auto &q:(mode==3?l:d))
                for (const auto &s:(mode==1?f:trees)) {
                    if (mode==2 && !large(s)) continue;
                    auto z=merge_at_root(q,s);
                    if (mode==2) z=lift_B(z,z.t);
                    if (!z.t) add_ac(inner,z);
                }
            for (const auto &z:inner) add_ac(out,direct(merge_at_root(e,z),reserve(e)));
            test(out,"high "+to_string(mode));
        }
    }

    Profile both_leaves(const Profile &u) {
        assert(u.t);
        return direct(merge_at_root(e,merge_at_root(e,u)),reserve(e));
    }
    Family refine_inner(const Family &need,const Family &more) {
        Family out;
        assert(!more.empty());
        for (const auto &x:need) for (const auto &y:more) if (y.t) {
            auto z=max_v(x,y,1);
            if (!accept(both_leaves(z))) add_ac(out,z);
        }
        return out;
    }

    // U is H minus the two leaves. Refine its table at the neighbor w of v.
    void leaves() {
        Family need,off,patch;
        for (const auto &u:l) {
            if (u.t) {
                if (!accept(both_leaves(u))) add_ac(need,u);
            } else {
#ifdef CHECK_PRIVATE_ARM
                // Split on the true U* value. In the low branch, the lower
                // bound on U* + DL* improves the DL* lower bound.
                assert(slots[5]==make_pair(5,11));
                auto x=u;
                if (u.v[39]!=missing && u.v[5]<-2) {
                    auto y=u;
                    y.v[5]=max(y.v[5],-2);
                    y.v[4]=max(y.v[4],-2);
                    y.normalize();
                    add_ac(patch,four().use(y,2,1));
                    x.v[11]=max(x.v[11],u.v[39]+3);
                    x.v[10]=max(x.v[10],x.v[11]);
                    x.normalize();
                }
                add_ac(patch,four().use(x,2,1));
#else
                add_ac(patch,four().use(u,2,1));
#endif
            }
        }
        cout<<"weak inner rows "<<need.size()<<endl;
        test(patch,"pendant");
        for (const auto &p:trees) if (kind(p)==1)
            for (const auto &z:l) if (!z.t) add_ac(off,both_leaves(merge_at_root(p,z)));
        test(off,"off core");
        assert(refine_inner(need,k).empty());

        Family one;
        for (const auto &p:f) if (kind(p)==1)
            for (const auto &z:d) if (!z.t) add_ac(one,merge_at_root(p,z));
        assert(refine_inner(need,one).empty());
        for (int type:{1,2}) {
            Family raw,side,arms,left;
            for (const auto &p:trees) if (kind(p)==type)
                for (const auto &z:d) if (!z.t)
                    add_ac(raw,lift_B(merge_at_root(p,z),0));
            auto weak=refine_inner(need,raw);
            cout<<"two contacts "<<type<<" weak "<<weak.size()<<endl;
            if (weak.empty()) continue;
            for (const auto &p:trees) if (kind(p)==type)
                for (const auto &z:both) if (!z.t) add_ac(left,merge_at_root(p,z));
            for (const auto &q:trees) add_ac(arms,reserve(q));
            for (const auto &x:left) for (const auto &w:arms)
                add_ac(side,direct(x,w));
            assert(refine_inner(weak,side).empty());
        }
    }
    void run() {
        decorated();
        for (int type:{2,0,1}) {
            plain(1,type);
            if (type!=2) plain(0,type);
        }
        high();
        leaves();
        cout<<"pass "<<frozen<<" size "<<basis.size()<<" extra "<<extra.size()<<endl;
    }
};
}
int main(int argc,char **argv) {
    assert(argc==4);
    build_rules();
    ContactGraphs g;
    ifstream a(argv[1]),b(argv[2]);
    g.read(a,b);
    positive_limit=12;
    Mandatory proof(g);
    proof.run();
    proof.freeze();
    proof.run();
    ofstream file(argv[3]);
    for (const auto &row:four().tab) {
        for (int v:row) file<<v<<' ';
        file<<'\n';
    }
    file.close();
    assert(file);
}
