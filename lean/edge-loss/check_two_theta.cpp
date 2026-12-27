// Two theta graphs with arbitrary trees, joined at a vertex of a cactus.
// See TwoTheta.md. Besides input checks, a second pass freezes both families.
#include "rank_three_rows.hpp"
#define CHECK_CACTUS_LOCAL
#include "check_cactus_all.cpp"

namespace {
bool large(const Profile &z) { return z.v[0]==missing; }

Profile reserve(const Profile &z) {
    return max_v(drop_full(z),shift_v(z,-2),z.t);
}

Family of_type(const Family &f,int a) {
    Family out;
    for (const auto &p:f) if ((large(p)?p.t:2)==a) out.push_back(p);
    return out;
}

Family combine(const Family &a,const Family &b) {
    Family out;
    assert(!a.empty() && !b.empty());
    for (const auto &p:a) for (const auto &q:b) {
        assert(p.t==q.t);
        add_ac(out,max_v(p,q,p.t));
    }
    return out;
}

struct Anchors {
    const Family &trees;
    Family parts,subtrees,all;
    bool frozen=false;

    Anchors(const Family &t,const Family &f) : trees(t) {
        for (const auto &q:t) if (large(q)) subtrees.push_back(q);
        for (const auto &q:f) if (large(q)) parts.push_back(q);
    }

    // A generation heuristic only. Some rows suffice alone but not in pairs.
    // The proof below rechecks all cuts with the final family and no heuristic.
    bool try_row(const Profile &z) const {
        auto path=[&](Profile x,initializer_list<int> steps) {
            for (int j:steps) x=merge_at_root(trees.at(j),x);
            return good(x);
        };
        if (!good(z) || !path(z,{194,0,1,0}) || !path(z,{203,0,1,0}) ||
            !path(z,{0,3,0,1,0}) || !path(z,{0,3,0}) || !path(z,{0}) ||
            !path(z,{1,0,0,0})) return false;
        auto w=z;
        if (!z.t) {
            auto y=merge_at_root(merge_at_root(leaf(),z),z);
            for (int j=0;j<49;++j) y=merge_at_root(leaf(),y);
            if (!path(y,{203,0,1,0})) return false;
        }
        for (int j=0;j<6;++j) {
            if (w.t) {
                auto y=merge_at_root(merge_at_root(leaf(),w),w);
                if (!path(y,{0}) || !path(y,{0,1,0}) || !path(y,{0,0,0,1,0}))
                    return false;
            }
            w=merge_at_root(leaf(),w);
        }
        return true;
    }

    Family uncovered(const Family &input) {
        Family rest;
        for (const auto &z:input) if (!covers(all,z)) {
            if (!frozen && try_row(z)) add_ac(all,z);
            else add_ac(rest,z);
        }
        return rest;
    }

    void mandatory() {
        Family arms,rows;
        for (const auto &q:trees) add_ac(arms,reserve(q));
        for (const auto &r:parts) if (r.t) for (const auto &q:arms) {
            auto z=merge_at_root(r,q);
            z.t=1;
            add_ac(rows,z);
        }
        assert(uncovered(rows).empty());
    }

    Family cut_at_p(int a,int h) const {
        Family rows;
        for (const auto &p:of_type(trees,a)) for (const auto &q:parts) if (q.t==h) {
            auto y=merge_at_root(p,q);
            add_ac(rows,lift_B(y,y.t));
        }
        return rows;
    }

    // mode 1: p interior, q interior. mode 2: p interior, q branch.
    // mode 3: p branch, q is not the opposite branch.
    Family cut_at_q(int a,int h,int mode,int c) const {
        Family side,paid,rows;
        if (mode==3) side=parts;
        else for (const auto &p:of_type(trees,a))
            for (const auto &s:(mode==1?parts:subtrees))
                add_ac(side,merge_at_root(p,s));
        for (const auto &q:of_type(trees,c)) add_ac(paid,reserve(q));
        for (const auto &r:side) if (!r.t || h) for (const auto &q:paid) {
            auto z=shift_v(merge_at_root(r,q),q.t*(1-r.t)*(1-h));
            z.t=0;
            add_ac(rows,z);
        }
        return rows;
    }

    Family cut_at_p_again(int a,int h,int mode,int c) const {
        Family inner,rows;
        for (const auto &q:of_type(trees,c)) for (const auto &s:(mode==1?parts:subtrees)) {
            auto z=merge_at_root(q,s);
            if (mode==2) {
                if (z.t>=h) add_ac(inner,lift_B(z,z.t-h));
            } else if (z.t==h) add_ac(inner,z);
        }
        for (const auto &p:of_type(trees,a)) for (const auto &q:inner) {
            auto y=merge_at_root(p,q);
            add_ac(rows,lift_B(y,y.t));
        }
        return rows;
    }

    Family two_branches(int a) const {
        Family arms,other,rows;
        for (const auto &q:trees) if (!q.t) add_ac(arms,merge_at_root(leaf(),q));
        for (const auto &b:arms) for (const auto &q:trees)
            add_ac(other,merge_at_root(b,q));
        for (const auto &p:of_type(trees,a)) for (const auto &s:other)
            add_ac(rows,merge_at_root(merge_at_root(p,s),reserve(leaf())));
        return rows;
    }

    Family beyond_leaf(int a,int mode) const {
        assert(mode==1 || mode==3);
        Family side,rows;
        if (mode==1) {
            for (const auto &p:of_type(trees,a)) for (const auto &q:parts)
                if (q.t) add_ac(side,merge_at_root(p,q));
        } else {
            for (const auto &q:parts) if (!q.t) add_ac(side,q);
        }
        for (const auto &r:side) for (const auto &y:trees) {
            auto z=merge_at_root(r,merge_at_root(leaf(),lift_B(y,y.t)));
            assert(!z.t);
            add_ac(rows,z);
        }
        return rows;
    }

    Family common_neighbour(int a,int count) const {
        Family rows;
        for (const auto &y:trees) for (const auto &p:of_type(trees,a)) {
            auto two=merge_at_root(merge_at_root(y,leaf()),leaf());
            if (count==2) add_ac(rows,lift_B(merge_at_root(p,two),p.t));
            else add_ac(rows,lift_B(merge_at_root(p,merge_at_root(leaf(),two)),0));
        }
        return rows;
    }

    void optional() {
        size_t cuts=0,late=0;
        for (int a:{0,1,2}) for (int h:{0,1}) {
            auto first=uncovered(cut_at_p(a,h));
            if (first.empty()) continue;
            for (int mode:{1,2,3}) for (int c:{0,1,2}) if (c || !h) {
                auto second=uncovered(combine(first,cut_at_q(a,h,mode,c)));
                if (second.empty()) continue;
                cuts+=second.size();
                auto third=uncovered(combine(second,cut_at_p_again(a,h,mode,c)));
                if (third.empty()) continue;
                late+=third.size();
                assert(h && c==2);
                auto more=mode==2?two_branches(a):beyond_leaf(a,mode);
                assert(uncovered(combine(third,more)).empty());
                if (mode==3) for (int count:{2,3})
                    assert(uncovered(combine(third,common_neighbour(a,count))).empty());
            }
        }
        cout << (frozen?"frozen":"search") << " third " << cuts << " late " << late
             << " rows " << all.size() << endl;
    }

    void verify() {
        assert(positive_limit==8);
        mandatory();
        optional();
        positive_limit=12;
        all=close_under_stems(all,trees);
        frozen=true;
        mandatory();
        optional();
        for (const auto &z:all) {
            assert(good(z));
            for (const auto &p:trees) assert(covers(all,merge_at_root(p,z)));
        }
        cout << "theta stem pairs " << trees.size()*all.size() << endl;
    }
};

#ifndef CHECK_THETA_PATTERNS
Family multiply(const Family &left,const Family &right) {
    Family out;
    for (const auto &p:left) for (const auto &q:right) add_ac(out,merge_at_root(p,q));
    return out;
}

void check_products(const Family &left,const Family &right,const Family &target) {
    for (const auto &p:left) for (const auto &q:right)
        assert(covers(target,merge_at_root(p,q)));
    cout << "verified " << left.size() << " by " << right.size() << " = "
         << left.size()*right.size() << endl;
}
#endif
} // namespace

#ifndef CHECK_THETA_PATTERNS
int main(int argc,char **argv) {
    assert(argc==2);
    Family f;
    assert(check_cactus_all(f)==0);
    sort(f.begin(),f.end(),[](const auto &a,const auto &b) {
        return tie(a.t,a.v)<tie(b.t,b.v);
    });
    auto trees=find_tree_family();
    assert(f.size()==487 && trees.size()==222 && covers(trees,leaf()));
    check_products(trees,trees,trees);
    for (const auto &z:trees) assert(covers(f,z));
    Anchors proof(trees,f);
    proof.verify();
    const auto &one=proof.all;
    auto left=multiply(f,one);
    // A direct bridge between the designated vertices has no middle cactus.
    for (const auto &z:one) add_ac(left,z);
    cout << "first " << left.size() << endl;
    auto seeds=multiply(left,one);
    cout << "two initial " << seeds.size() << endl;
    auto two=close_under_stems(seeds,f);
    cout << "two final " << two.size() << endl;
    for (const auto &z:two) assert(good(z));
    for (const auto &z:one) assert(covers(left,z));
    check_products(f,one,left);
    check_products(left,one,two);
    check_products(f,two,two);
    ofstream out(argv[1]);
    assert(out);
    rank_three::write(out,one);
    rank_three::write(out,two);
    out.close();
    assert(out);
}
#endif
