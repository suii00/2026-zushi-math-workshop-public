// A finite certificate for 31 d <= 6 n - 1 on every rooted tree.
// First attach all children of order one, then the larger children.
#define CHECK_TREE_OPTIMAL
#include "check_tree_cost.cpp"

int main() {
    build_rules();
    const auto e = leaf();
    vector<Profile> stars;
    for (auto z = e; !covers(stars,z); z = merge_at_root(z,e))
        stars.push_back(z);
    const auto trees = find_family(stars,false);

    // Recheck every inclusion needed for induction, without using birth rounds.
    if (!covers(stars,e)) return 1;
    for (const auto &p : stars) {
        if (!covers(stars,merge_at_root(p,e))) return 1;
        if (!covers(trees,p)) return 1;
    }
    size_t pairs = 0, forced = 0, singletons = 0, need_sum = 0;
    for (const auto &p : trees) {
        if (!p.good()) return 1;
        forced += p.t;
        singletons += p.singleton;
        bool direct = false;
        for (int i = 0; i < W; ++i) direct |= p.v[2*i] > fee[i];
        need_sum += !direct;
        for (const auto &q : trees) {
            if (q.singleton) continue;
            if (!covers(trees,merge_at_root(p,q))) return 1;
            ++pairs;
        }
    }
    cout << "rules " << single_rules.size() << ' ' << double_rules.size() << '\n'
         << "stars " << stars.size() << " trees " << trees.size()
         << " forced " << forced << " singletons " << singletons << '\n'
         << "ordered pairs " << pairs << " need sum " << need_sum << '\n';
}
