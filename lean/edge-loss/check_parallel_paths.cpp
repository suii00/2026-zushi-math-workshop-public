// Any number of internally disjoint paths, with arbitrary attached trees.
#define CHECK_PARALLEL
#include "check_theta_branch.cpp"
#include "check_theta.cpp"
#undef CHECK_PARALLEL

int main() {
    auto b = verify_branches(true);
    auto t = find_tree_family();
    for (auto &x : t) require(x.good1());
    Theta check(t,b);
    check.decorated_p();
    check.mandatory();
    // The direct edge with one other nonempty path is included here.
    check.junctions();
    // At least two nonempty paths, and one of them has a nontrivial
    // rooted tree of internal vertices. Isolate this tree last.
    Family extra;
    for (auto &u : check.rest) for (auto &v : check.rest) {
        auto r = merge_at_root(u,v);
        auto a = two(check.one,r,drop_full(check.one));
        a.t = 0;
        add_antichain(extra,a);
    }
    for (auto &z : extra) require(check.cert.accept(z));
    for (bool second : {false,true}) for (bool junction : {true,false})
        check.local(second,junction);
    cout << "parallel fallback=" << check.rescued << " refined=" << check.refined
         << " separate=" << extra.size() << '\n';
    check.cert.verify();
}
