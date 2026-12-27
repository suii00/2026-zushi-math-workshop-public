#pragma once
// Simultaneous repair at the two neighbours of q. See CyclePair.md.
// Include after crown_groups.hpp.
namespace {
struct PairCuts : CrownGroups {
    using CrownGroups::CrownGroups;

    static Profile mandatory(const Profile &x,const Profile &y) {
        auto z=merge_at_root(x,y);
        z.t=1;
        return z;
    }

    // Force the nominal contribution of q, in both orders of the arms.
    Profile branches(const Profile &u,const Profile &w) const {
        return max_v(mandatory(mandatory(e,u),w),mandatory(mandatory(e,w),u),1);
    }
    struct Head {
        Profile normal,empty;
        bool covers(const Head &b) const {
            return weaker(normal,b.normal) && weaker(empty,b.empty);
        }
    };

    // Which costs can be reserved at u,w before deciding what to do at p?
    Head prepare(const Profile &u,const Profile &w,int cost) const {
        assert(cost==2 || cost==3);
        auto a=drop_full(u),b=drop_full(w);
        auto neither=branches(a,b);
        auto one=max_v(branches(u,b),branches(a,w),1);
        auto both=branches(u,w);
        auto x=max_v(neither,shift_v(both,-cost),1);
        x=max_v(x,shift_v(one,-2),1);
        x=max_v(x,branches(reserve(u),reserve(w)),1);
        auto y=max_v(x,shift_v(one,-1),1);
        return {x,y};
    }

    vector<Head> prepare_all(const Family &us,const Family &ws,int cost,bool skip_points) const {
        vector<Head> heads;
        for (const auto &u:us) for (const auto &w:ws) {
            if (skip_points && !large(u) && !large(w)) continue;
            auto pair=prepare(u,w,cost);
            if (any_of(heads.begin(),heads.end(),[&](const auto &z){return z.covers(pair);}))
                continue;
            erase_if(heads,[&](const auto &z){return pair.covers(z);});
            heads.push_back(pair);
        }
        assert(!heads.empty());
        return heads;
    }

    Profile combine(const Profile &q,const Profile &v) const {
        assert(q.t && v.t);
        return max_v(merge_at_root(merge_at_root(e,q),v),merge_at_root(merge_at_root(e,v),q),0);
    }
    Profile assembled(const Head &h,const Profile &v) const {
        return max_v(combine(h.normal,v),drop_full(combine(h.empty,v)),0);
    }
    void require_pairs(const vector<Head> &heads,const Family &vs,const string &label) {
        Family rows;
        for (const auto &h:heads) for (const auto &v:vs) add_ac(rows,assembled(h,v));
        require_roots(rows,label);
    }
};
} // namespace
