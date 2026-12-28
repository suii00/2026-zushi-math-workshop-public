#pragma once
// Search heuristic only. check_private_arm.py independently tests all
// resulting lower bounds, including those from the unmodified base families.
namespace {
bool private_candidate(const Profile &z) {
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
}
} // namespace
