# Nineteen retained points and five or four collinear additions

Retain nineteen of the original Table 3 points in problem 15 and add five real points outside the original set. If at least four additions are collinear, some determined line has absolute open-side imbalance at most one. Assume for a contradiction that every determined line has absolute open-side imbalance at least two. For a rotation witness through a point, write \(D\) for the off-line signed count and \(T\) for the signed count along the two rays about the point. The half-turn requires \(|T|>|D|\ge 2\), so every witness line contains at least four points. [Rotation argument](sharp-twenty.md)

Among the 70 deletion representatives under rotation, 60 have thirteen hard old pivots and ten have fifteen. A hard pivot has no possible witness carrying zero additions, even when the signs of all off-line additions are allowed independently. The exact interleavings on original lines give the following combined capacities for hard old and new pivots.

- A witness with one addition can serve at most two pivots.
- A witness with two additions can serve at most two pivots if it has at most three retained old points and at most three otherwise.
- An original rich line with four additions can serve at most five pivots. A carrier with at most two retained points and four additions serves at most four, and at most two if it has at most one retained point.

The first two bounds account for all possible outside signs. The third uses the same interleavings on original rich lines, with the other bounds following from the number of eligible endpoint ranks when the off-line sum has the appropriate parity. [Capacity checks](nineteen_four_collinear15.py)

## Five collinear additions

Let \(L\) be the common carrier. If it has at least two retained points, it is one of the original determined lines. A witness away from \(L\) carries at most one addition, needs at least three retained points, and serves at most two hard old pivots, or at most one if it also serves a new pivot.

If \(L\) contains one old point, at least twelve hard pivots need witnesses off \(L\), requiring at least six different rich lines among the five additions. Hence at least one addition is a rich-line intersection and together with the old point determines \(L\). If \(L\) contains no old point, it has only two eligible new endpoints. At least three new pivots and at least thirteen hard old pivots need off-axis witnesses, requiring at least eight rich lines. Five additions with at most one rich-line intersection would meet at most seven, since the origin has rich degree three and every other external point has rich degree at most two. Therefore two rich intersections determine \(L\).

With at most one old point on a candidate axis, its possible old/new pivot capacities are calculated from their axial ranks and actual fixed off-side difference. The necessary number of distinct rich lines is compared with the sum of the five largest intersection multiplicities on that axis. The exact collinear insertion search tests 8,940 axes with at least two retained points, 335 with exactly one, and 157 with none. There are no successful insertions. [Verifier](collinear_nineteen15.py)

## Four collinear additions

Let \(L\) carry the four additions and let \(E\) be the exterior point. A thin witness with additions necessarily carries both \(E\) and one axial point. Write \(k\) for the number of such thin spokes and \(r(p)\) for the original rich incidence of an addition. By charging at most two pivots per rich incidence and two per thin spoke, the off-axis capacity is at most
\[
2\left(r(E)+k+\sum_{p\in L\text{ new}}r(p)\right).
\]
Each rich line used twice appears in two rich incidences and has actual capacity at most three, so a shared rich line loses at least one from this upper bound. If \(L\) itself is an original rich line, each of its four axial incidences must be subtracted from the off-axis allowance. The four-collinear proof uses the exclusion of three additions from the union of rich hubs and intersections of one rich and at least two thin lines. In particular any possible arrangement has at most two rich hubs. [Three-anchor theorem](nineteen-three-anchors.md)

### Original rich carrier

At least thirteen pivots must be served off \(L\). If \(E\) is a rich hub, at most one axial point is another hub and at most one thin spoke runs through \(E\). There are at most four rich lines off \(L\). For an ordinary exterior hub of degree two, at most two of those lines can have the extra capacity of a double-addition rich line, giving capacity at most twelve including the thin spoke. If \(E\) is the origin, its three rich lines have only three original old points apiece and there is no thin spoke. If \(E\) has rich degree zero, there are at most three off-axis rich lines contributed by axial points and at most three thin spokes, again giving twelve. An exterior with one rich and at most one thin gives at most four rich lines, one extra pivot on the exterior rich line, and two on the thin line. Consequently \(E\) is one of the 45 intersections of one rich and at least two thin lines. The finite hard-pivot placement test leaves no template.

### Only one selected secant at the exterior

Suppose only one selected witness carrying additions contains \(E\). Its original secant is rich or thin. The off-axis capacity is at most twice the sum of one plus the axial rich incidences. An original thin axis has at most one ordinary rich hub and misses the origin, so its axial rich incidences are at most five. This gives at most twelve off-axis pivots, insufficient even at maximal axial capacity four. A nonoriginal axis can serve only two pivots. It therefore needs seven axial rich incidences, from the origin, one ordinary hub and two ordinary axial points each on one rich line. The four axial positions are all fixed by this incidence pattern. If the exterior secant is rich, it is distinct from the seven axial rich lines because a shared line would lose capacity. A thin exterior secant joins \(E\) to one of the four axial points.

There are 3,942 resulting axial quadruples. Removing a fixed-side difference of zero or intersecting the affine half-plane constraints from each determined line of the fixed 23 points gives an exact necessary interval on the exterior secant. A line of signed count one in absolute value needs the exterior point strictly on the more populated side. A signed count of absolute value two allows the boundary as well. There are 16,767 deletion and quadruple combinations with a possible interval from the old secants. None retains an interval when all fixed secants are included. The interval proof allows additional unused original secants through \(E\).

### Exterior rich hub

An original nonrich carrier can be tested with \(E\) chosen from the 76 rich hubs. The finite replay yields 455 fully located templates and seven with a single free axial point, all rejected.

For a nonoriginal carrier, at most one axial point is a rich hub. If \(E\) is the origin, its own pivot needs a shared central rich line, which makes the off-axis capacity fall below sixteen. If \(E\) and the axial hub are both ordinary, the needed sixteen off-axis pivots require every axial point to be rich and one thin spoke at \(E\). This spoke cannot meet the axial hub, since an original thin line contains at most one rich hub. It therefore fixes another axial point at a rich-thin intersection, which determines \(L\) along with the axial hub.

The remaining possible axial hub is the origin. At least two of the other three axial points belong to rich lines. If all three do, their carriers and the pencil through the origin determine their positions for each direction. If just two do, the remaining one needs the exterior thin spoke as its carrier, unless that spoke meets one of the two rich axial points. In the latter case the rich-thin intersection itself fixes \(L\) together with the origin. The fixed-axis search and the exact pencil checks reject every configuration, including 78,937 located layouts for thirteen hard pivots and 89 for fifteen. [Four-addition verifier](nineteen_four_collinear15.py)

### Exterior with at most one rich incidence and at least two selected secants

An exterior point with at least two selected secants is their finite intersection. Let \(k\) count its selected thin spokes, and let \(R_L\) be the sum of rich incidences on the four axial points. If \(L\) is nonoriginal, the axial capacity is at most two and the off-axis bound requires \(R_L+r(E)+k\ge 8\).

- If two axial hubs include the origin, they determine \(L\). If both hubs are ordinary and the axis misses the origin, \(R_L\le6\). When \(r(E)=0\), at least two thin spokes meet rich axial points. Both endpoints therefore come from the finite rich intersections on \(L\). When \(r(E)=1\), the exterior can have just one thin incidence since the other two additions are already hubs in the anchor theorem. That spoke meets a rich axial point, and \(E\) is its intersection with a rich line.
- If the origin is the only axial hub, at least one thin spoke meets an ordinary rich axial point. Indeed at least \(5-r(E)-k\) of the three ordinary axial points must be rich, and the origin lies on no thin line. The origin and that rich-thin intersection determine \(L\).
- If an ordinary hub is the only axial hub, \(R_L\le5\), so \(r(E)+k\ge3\). At least one thin spoke meets an ordinary rich axial point. With \(m\) ordinary rich points, the required incidence count gives \(m+k\ge6-r(E)\). At most one spoke meets the hub and at most \(3-m\) meet an ordinary point without a rich incidence. The hub and a rich-thin intersection again determine \(L\).
- With no axial hub, the only possibility has four axial rich points, one exterior rich incidence and three thin spokes. Two rich-thin intersections determine \(L\).

For an original thin axis, test the entire catalogue of eligible exterior intersections. For each axis and exterior point, give each axial location its rich incidence count plus one if an exterior thin secant hits it. Choose at most four locations and add the exterior rich count. Respect the two-anchor bound on the chosen locations and exterior point. This upper bound leaves no original thin axes and 108,852 nonoriginal axis/exterior pairs. The enumeration of up to four locations includes every position that could support an off-axis rotation witness. Any remaining point is free on \(L\).

For every location list, take the union of possible hard old pivot masks, with one- and two-addition masks chosen according to the exterior incidences. Inclusion in an axial line or an exterior-only rich line is also allowed. Deletion-indexed bit sets perform this check for all retained sets at once. Of 9,316,812 geometric layouts, 126,010 pass the hard-pivot filter and the necessary axial count. All have four fixed axial locations and fail the exact determined-line test. [Low-rich exterior verifier](nineteen_four_low_exterior15.py)

## Replay

```sh
D=research-round-16/geometry
python3 -B "$D/collinear_nineteen15.py"
python3 -B "$D/nineteen_four_collinear15.py"
python3 -B "$D/nineteen_four_collinear15.py" --hub-exterior-original-axis
python3 -B "$D/nineteen_four_collinear15.py" --hub-exterior-sparse-axis
python3 -B "$D/nineteen_four_low_exterior15.py"
```
