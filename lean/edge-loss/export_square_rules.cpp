// Export the two direct square operations of CactusExact.md, section 4.
#define CHECK_CACTUS_DENSE 13
#define CHECK_TREE_OPTIMAL
#include "check_tree_cost.cpp"
#include "cactus_square_pair.hpp"

int main() {
    static_assert(W == 20 && peg_weight == 13);
    build_rules();
    for (int i = 0; i < W-1; ++i)
        cout << "word " << i << " " << (words[i].empty() ? "-" : words[i]) << "\n";
    for (int side : {0, 1}) {
        SquarePair sq(side);
        // Two singleton inputs give a bare 4-cycle. No root is compulsory.
        auto bare = sq.apply(leaf(), leaf());
        Profile lower;
        lower.t = 0;
        lower.odd = 10; // 3*4 - 2
        // After D at x, two jumps suffice to leave one peg away from x.
        lower.v[index_of("D_")] = -3;
        if (bare.odd != lower.odd || !covers({lower}, bare)) return 1;
        for (auto [k, i, j, g] : sq.rules)
            cout << "rule " << side << " " << k << " " << i << " " << j << " " << g << "\n";
        for (int mask = 0; mask < 4; ++mask)
            for (int i = 0; i < 38; ++i) for (int j = 0; j < 38; ++j) {
                Profile a, b;
                a.t = mask & 1;
                b.t = mask >> 1;
                a.odd = i % 26;
                b.odd = j % 26;
                a.v[i] = 0;
                b.v[j] = 0;
                auto out = sq.apply(a, b);
                cout << "pair " << side << " " << mask << " " << i << " " << j
                     << " " << out.t << " " << out.odd;
                for (int v : out.v) cout << " " << v;
                cout << "\n";
            }
    }
}
