# Two sparse four-new axes and the minimum number of hard pair supports

In the shared-four configuration suppose U and V each contain at most one retained original point. Let exactly two original triple lines go through the exterior P as selected witnesses. If only two further lines serve as two-new witnesses of hard old points, some determined line has open-side difference at most two. The smaller numbers of hard pair supports are covered by the [low-support argument](sixteen-shared-four-two-few15.md).

The capacity bound gives h≤6+2N. In its equality case, each axis needs one hard old point, each triple needs two, and each of the N two-new hard supports needs two. Their assigned old masks are pairwise disjoint. The two remaining hard points give an anchor on each of the sparse axes. Both axes have exactly five points in all and each can serve at most one further pivot, which is a new point. Thus P needs an external witness, and at least five of the other seven additions need one as well.

For each of the two original triple lines choose an eligible two-point hard mask. For each of the N distinct rich hard lines choose its full two-point mask. Across the 6,783 deletion orbits, the counts with finite fresh P are 402,138, 1,063,533, 864,380 and 120,255 for h=10,12,14,16 respectively. If neither triple has more than three retained points, each uses all its available rotation positions on hard old pivots. P then needs a further rich line. This first test leaves 33,078, 74,622, 36,744 and 996 templates respectively.

The rich lines other than the two selected triples have a limited number of new incidences. At P count the actual number through it. On each triple line the two other additions occupy two distinct fresh points different from P. Enumerate its finite fresh intersections with the other rich lines and sum the two largest multiplicities, permitting zero for an empty slot. For the remaining three new points allow two incidences each and one extra for the origin if neither triple already contains it. This bounds the total number of incidences available to all roles on those other rich lines.

On the N+2 mandatory supports enumerate the old/new interleavings with P fixed at its actual position or side and require all assigned old pivots. A dynamic program counts incidences on the non-triple rich lines, tracks whether P can pivot and maximizes the sum of eligible other-new counts. Other rich lines may carry one or two new points if selected. Only 212, 455, zero and zero templates can cover P and reach five other new pivot positions within their incidence budgets.

In every surviving template all the hard rich lines avoid P. Their endpoints must therefore consist of an exclusive U point and an exclusive V point. On each axis label its exclusive points by the two triple lines and the remaining free slot. An arm assigned to the first or second slot fixes its intersection with the corresponding triple line. If all the arms use the free slot, two of them fix their intersection there. Thus on each axis there is at least one fixed fresh anchor beside the mandatory old pivot. Test both assignments of old pivots, enumerate the endpoint labels, and require every selected two-new line to contain exactly two new points. For h=10 the 4,348 surviving placements all fix the eight additions; for h=12 there are none. Every one has a determined line of open-side difference at most two.

Run from the repository root

```sh
python3 -B research-round-16/geometry/sixteen_shared_four_two_sparse15.py
```

The output is in `sixteen-shared-four-two-sparse.log`.
