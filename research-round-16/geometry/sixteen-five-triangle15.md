# Three supported sides of the exterior triangle

Retain sixteen of the original points, put five of the eight additions on L, and let the three exterior additions be noncollinear. Suppose each side of the exterior triangle is selected as a rotation witness containing three additions. Alternatively, suppose two sides are selected with three additions and the third is a selected witness with two additions for a hard retained pivot. Both cases force a determined line whose open-side difference is at most two.

In a counterexample each selected side has at least five points. A three-new side therefore contains a retained pair. A two-new hard side contains at least three retained points and is an original rich line. In either case all three exterior vertices are fixed fresh intersections of three of the 153 original determined lines. At most three hard points can be served by L, and the eligible hard masks on each of the three sides have size at most two even after taking their union over all interleavings for the appropriate two- or three-new role. The verifier checks the union bounds for all deletions. Since at least ten retained points are hard, another rich transversal is needed. Its two additions consist of one exterior and one axial point.

Enumerating the original-line triangles with distinct, finite, fresh vertices leaves 6,416 with at least one rich line other than a side through a vertex. Of these, 6,357 have one such transversal, 54 have two, and five have three. For each deletion, choose the three-new sides and the subset of remaining rich transversals used for hard old pivots. In the second case the two-new side is required to have a nonempty eligible hard mask. Any hard point left outside all these masks must rotate on L.

When L has two or more retained points, enumerate each original determined line through the uncovered hard points. The three-new sides and selected transversals fix their axial hits. No hit may lie on the selected two-new side, if there is one. The three exterior and all fixed axial coordinates yield a located pivot bound on every selected line. For three three-new sides, 2,603 layouts enter that check and none survives. For two three-new sides plus the two-new hard side the counts are 2,057 and eight. All eight have two remaining axial points and fail the fixed base-line bound or the one-carrier insertion sweep.

When L contains at most one retained point it has at most two pivot positions, so at most one hard point may be uncovered. This leaves 52 and four templates in the respective cases. For each, enumerate all axial-point interleavings with the fixed exterior and retained positions on every relevant original line. The three-new sides require their axial point, the two-new side requires none, and the other rich lines may contain zero or one. Combine hard and exterior masks, maximizing axial pivots as described in the [five plus three proof](sixteen-five-three-axes15.md). Every template misses at least one necessary requirement. The exhaustive checks cover arbitrary real carrier positions.

Run from the repository root

```sh
python3 -B research-round-16/geometry/sixteen_five_triangle15.py
```

The output is in `sixteen-five-triangle.log`. This proof covers the selected-side conditions above; a third triangle side having an unselected coincidence adds no extra requirement to this argument.
