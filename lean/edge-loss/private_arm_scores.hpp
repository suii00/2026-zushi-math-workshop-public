#pragma once
// Search heuristic only. check_private_arm.py independently tests all
// resulting lower bounds, including those from the unmodified base families.
namespace {
bool private_candidate(const Profile &z) {
#ifdef CHECK_LEAF_PARENT
    // Search only. Final checks in check_leaf_parent.cpp use the actual
    // tree rows and do not rely on either heuristic.
    auto score=[&](const array<int,W> &c) {
        int best=missing;
        for (int i=0;i<W;++i) best=max(best,z.v[2*i]+c[i]);
        for (int i=S;i<N;++i) if (z.v[i]!=missing) {
            auto [a,b]=slots[i-S];
            int n=z.v[i]+c[a/2]+c[b/2];
            best=max(best,(n+(n>0))/2);
        }
        return best;
    };
    if (score({0,0,0,-15,-5,-10,0,-5,5,0,-25,-20,-10,-15,-5,-10,-5}) < -2-z.t)
        return false;
#ifdef CHECK_LEAF_BRANCH
    return score({3,3,8,-7,3,-2,3,3,3,3,-17,-12,-2,-7,3,-2,3})>=0;
#else
    return true;
#endif
#else
    const auto &v=z.v;
    int b=max({v[3],v[4],v[5],v[9],v[11]-5,v[13]+5,v[15]-5,v[19]});
    if (v[34]!=missing) {
        int x=v[34]-5;
        b=max(b,(x+(x>0))/2);
    }
    int a=max({b,v[3]+5,v[9]+5,v[11]});
    if (!z.t) return b>=-2 && a>=0;
    int p=max(v[2],v[8]),q=v[12]+5;
    int lo=max({a,p+5,q,v[14]-5,v[10]});
    int mid=max({a,p,q}),hi=max({b,p,q-5});
    return b>=-7 && a>=-5 && lo>=-1 && mid>=-3 && hi>=-4 && (lo>=0 || b>=-5);
#endif
}
} // namespace
