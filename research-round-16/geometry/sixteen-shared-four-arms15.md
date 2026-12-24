# Four ordinary rich arms between two shared four-new carriers

Let two selected triple lines pass through the exterior P in the shared-four configuration. Call a distinct two-new hard witness ordinary if it avoids P. Each such original rich line has one exclusive addition on U and one on V; a line through the shared addition X and another addition would instead be U, V, or PX. Four ordinary arms are impossible in a counterexample even if more were initially selected.

Choose any four ordinary arms. U meets them at at most three exclusive positions, so two arms meet at a finite fresh point Q on U. There is at least one other distinct hit because four rich lines have no fresh quadruple concurrence. If there is another multiple hit, it gives a second point on U determined by original lines. Otherwise the multiplicities on U are (2,1,1) or (3,1). For (2,1,1) at most one of the two singleton hits can avoid the two selected triple lines, since two of the three exclusive slots are on these lines. For (3,1) the triple-rich hit is the origin. Every original determined line through it is one of those three rich arms, so this hit cannot be on either selected triple line. It uses the unique free exclusive slot, and the singleton hit must lie on a selected triple. In each case U is the join of Q to a distinct fresh intersection of a remaining rich arm with an original determined line. The same argument fixes V.

For each four-arm set enumerate these candidate axes. An axis with three distinct hits requires both selected triple rays to pass through two different hits. With two distinct hits, at least one ray passes through a hit; test all original determined choices for the other and require that the rays and arms together still use at most three exclusive positions. Pair candidate axes with the same two rays, removing collisions, points at infinity, or original additions. Pairs of original carriers are covered by the [finite carrier theorem](sixteen-shared-four-carriers15.md).

Only 171 further layouts remain, each fixing all eight additions. The original-line signed-count filter leaves 532 layout/deletion pairs, each of which has a determined line with open-side difference at most two.

A direct check also shows that at a finite fresh intersection P of the two selected triple rays, at most one rich line other than the rays passes through P. Consequently any remaining counterexample with exactly two selected triples can assign at most three ordinary rich arms and at most one further hard line through P. With sparse U and V, this excludes h≥14. For h=12, three ordinary arms and one special arm through P are necessary. [Sparse-axis capacities](sixteen-shared-four-two-sparse15.md)

Run from the repository root

```sh
python3 -B research-round-16/geometry/sixteen_shared_four_arms15.py
```

The output is in `sixteen-shared-four-arms.log`.
