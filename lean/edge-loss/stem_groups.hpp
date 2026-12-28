#pragma once
// Build a finite family closed under the addition of any rooted tree by a
// bridge, then recheck with insertion turned off. Include after the profile
// operations in check_cactus_ears.cpp.
#ifdef CHECK_JOINT_ARMS
#include "arm_pair_scores.hpp"
#endif
#if defined(CHECK_PRIVATE_ARM) && !defined(CHECK_RANK29_CACTUS)
#include "private_arm_scores.hpp"
#endif
#ifdef CHECK_RANK29_CACTUS
#include "Rank29Cactus.hpp"
#endif
namespace {
// Shared terminal adjustments and the two previously verified input files.
[[maybe_unused]] bool large(const Profile &z) { return z.v[0]==missing; }
[[maybe_unused]] int kind(const Profile &z) { return large(z)?z.t:2; }
Profile reserve(const Profile &z) {
    return max_v(drop_full(z),shift_v(z,-2),z.t);
}
// Reserve one jump per possibly occupied root, then remove its
// contribution to the independence-number reference and its bit.
[[maybe_unused]] Profile one_step(const Profile &z) {
    auto y=reserve(z);
    for (int i=0;i<W;++i) if (z.v[2*i]!=missing)
        y.v[2*i]=max(y.v[2*i],z.v[2*i]-5);
    for (int i=S;i<N;++i) if (z.v[i]!=missing) {
        auto [a,b]=slots[i-S];
        int count=(a%2==0)+(b%2==0);
        y.v[i]=max(y.v[i],z.v[i]-5*count);
    }
    y=shift_v(y,z.t);
    y.t=0;
    y.normalize();
    return y;
}
struct ContactGraphs {
    Family cactus,trees,small,low,theta,both;
    void read(istream &a,istream &b) {
        int rank,words,fields,empty;
        assert(a >> rank >> words >> fields >> empty);
        assert(rank==3 && words==W && fields==N && empty==missing);
        rank_three::read(a,cactus,487);
        rank_three::read(a,trees,222);
        rank_three::read(a,small,8969);
        rank_three::read(a,low,11657);
        a >> ws;
        assert(a.eof());
        rank_three::read(b,theta,3714);
        Family paired; // Not used here, but check the entire file.
        rank_three::read(b,paired,23844);
        b >> ws;
        assert(b.eof());
        assert(rank_three::pack(trees)==rank_three::pack(find_tree_family()));
#ifdef CHECK_RANK29_CACTUS
        rank29::prepare(cactus,low);
#endif
        both=theta;
        for (const auto &z:cactus) if (large(z)) add_ac(both,z);
    }
};

struct StemGroups {
    const Family &trees;
    Family basis,extra;
    bool frozen=false;

    StemGroups(const Family &trees_,const Family &base) : trees(trees_),basis(base) {}

    bool covered(const Profile &z) const {
#ifdef CHECK_RANK29_CACTUS
        return rank29::allows(z);
#else
        return covers(basis,z) || covers(extra,z);
#endif
    }

    // This search only decides whether to try a stronger cut. It is not used
    // by the final coverage or closure tests. No failed extension is inserted.
    bool accept(const Profile &z) {
#ifdef CHECK_RANK29_CACTUS
        return covered(z);
#else
        if (covered(z)) return true;
        if (frozen || !good(z)) return false;
#ifdef CHECK_JOINT_ARMS
        if (!arm_candidate(z)) return false;
#endif
#ifdef CHECK_PRIVATE_ARM
        if (!private_candidate(z)) return false;
#endif
        Family local;
        deque<Profile> pending{z};
        while (!pending.empty()) {
            auto head=pending.front();
            pending.pop_front();
            if (covers(local,head)) continue;
            add_ac(local,head);
            for (const auto &p:trees) {
                auto next=merge_at_root(p,head);
                if (!good(next)) return false;
#ifdef CHECK_JOINT_ARMS
                if (!arm_candidate(next)) return false;
#endif
#ifdef CHECK_PRIVATE_ARM
                if (!private_candidate(next)) return false;
#endif
                if (!covered(next) && !covers(local,next)) pending.push_back(next);
            }
        }
        for (const auto &w:local) add_ac(extra,w);
        return true;
#endif
    }

    Family unresolved(const Family &rows) {
        Family out;
        for (const auto &z:rows) if (!accept(z)) add_ac(out,z);
        return out;
    }

    Family refine(const Family &missing_rows,const Family &more) {
        if (missing_rows.empty()) return {};
        assert(!more.empty());
        Family out;
        for (const auto &z:more) if (!accept(z)) for (const auto &w:missing_rows) {
            assert(w.t==z.t);
            auto next=max_v(w,z,z.t);
            if (!accept(next)) add_ac(out,next);
        }
        return out;
    }

    void freeze() {
#ifdef CHECK_RANK29_CACTUS
        // The exterior price certificate was checked before the first pass.
        frozen=true;
#else
        for (const auto &z:extra) add_ac(basis,z);
        extra.clear();
        frozen=true;
        for (const auto &z:basis) {
            assert(good(z));
            for (const auto &p:trees) assert(covers(basis,merge_at_root(p,z)));
        }
        cout << "closed " << basis.size() << " products " << basis.size()*trees.size() << endl;
#ifdef CHECK_RANK_FOUR_ROWS
        rank_three::write(clog,basis);
#endif
#endif
    }
};
} // namespace
