#pragma once
// Include after check_cactus_ears.cpp. A hint in the two searches, then
// an independent test of all remaining pairs in check_joint_arms.cpp.
namespace {
Profile arm_round(Profile z,int r) {
    assert(0<=r && r<5);
    for (int i=0;i<N;++i) if (z.v[i]!=missing) {
        int residue=(i<S?r:2*r);
        z.v[i]+=(residue-z.v[i]+200)%5;
    }
    for (int i=0;i<S;i+=2) z.v[i]=max(z.v[i],z.v[i+1]);
    z.normalize();
    return z;
}

[[maybe_unused]] bool arm_candidate(const Profile &z) {
    if (!good(z)) return false;
    if (z.t) return true;
    auto u=arm_round(z,4);
    return good(merge_at_root(merge_at_root(leaf(),u),u));
}
} // namespace
