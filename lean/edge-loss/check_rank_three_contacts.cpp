// The adjacent three- and four-valent cases of RankThreeTables.md.
#include "rank_three_rows.hpp"
namespace contact_proof {
#include "check_three_contacts.cpp"
}

rank_three::ContactRows rank_three::contacts() {
    using namespace contact_proof;
    Family f;
    assert(check_cactus_all(f)==0);
    std::sort(f.begin(),f.end(),[](const auto &a,const auto &b) {
        return std::tie(a.t,a.v)<std::tie(b.t,b.v);
    });
    auto trees=find_tree_family();
    assert(tree_certificate(trees));

    // Three-valent neighbour. Keep both sets of candidates before stems.
    Family three=avoid_q(f);
    for (const auto &z:require_q(f)) three.push_back(z);

    // Four-valent neighbour, mandatory after the entry vertex is removed.
    // All the attached graphs needed here are trees.
    Family qs,optional,arms,all;
    for (const auto &q:trees) if (q.t) add_ac(qs,q);
    for (const auto &a:trees) {
        if (!a.t) add_ac(optional,a);
        add_ac(all,paid(a));
        if (many(a)) add_ac(arms,paid(a));
    }
    auto base=append_one(qs,optional);
    auto line=append_one(append_one(base,optional),all);
    auto fork=append_one(append_one(base,arms),arms);
    auto two=two_leaves(trees,qs,arms);
    auto leaves=three_leaves(trees,qs);
    Family inner,four;
    for (const auto *family:{&line,&fork,&two,&leaves})
        for (const auto &z:*family) add_ac(inner,z);
    for (const auto &p:trees) for (const auto &z:inner)
        add_ac(four,lift_B(merge_at_root(p,z),0));
    std::cout << "adjacent degree 3 " << three.size()
              << " degree 4 mandatory " << four.size() << std::endl;
    return {pack(f),pack(trees),pack(three),pack(four)};
}
