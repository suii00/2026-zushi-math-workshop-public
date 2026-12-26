// Export raw vectors and rule indices only. Verification does not call the original merger.
#define CHECK_TREE_OPTIMAL
#include "check_tree_cost.cpp"
int main() {
    build_rules();
    auto leaf0=leaf();
    vector<Profile> stars;
    for (auto z=leaf0; !covers(stars,z); z=merge_at_root(z,leaf0))
        stars.push_back(z);
    auto trees=find_family(stars,false);
    for (auto [k,i,j]:single_rules) cout<<"S "<<k<<' '<<i<<' '<<j<<'\n';
    for (auto [k,i,j,u,v]:double_rules) cout<<"P "<<k<<' '<<i<<' '<<j<<' '<<u<<' '<<v<<'\n';
    auto dump=[](char c,const Profile& r) {
        cout << c << ' ' << r.t << ' ' << r.singleton;
        for (int v:r.v) cout << ' ' << v;
        cout << '\n';
    };
    for (const auto& p:stars) dump('A',p);
    for (const auto& p:trees) dump('T',p);
}
