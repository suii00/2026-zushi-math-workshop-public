# Fifteen retained points and nine additions in general position

Keep any fifteen of the twenty-one Table 3 points and add nine distinct points outside the original set, with no three additions collinear. The resulting 24-point set has a determined line of absolute open-side imbalance at most two.

This bound is attained. In the sixteen-retained witness, move the old point \((1,-5)\) to \((15/16,-77/16)\). The nine additions are in general position, and 26 of the 198 determined lines have imbalance two. The overlap, general position, and minimum are checked by the Lean kernel and by independent affine rational arithmetic. [Lean witness](SharpWitness15Retained.lean) · [Lean replay](witness15-retained-lean.log) · [Histogram](witness15-general.log)

Assume all determined lines have imbalance at least three. A half-turn about each point gives a witness whose on-line signed ray count has magnitude greater than its off-line difference. There must be at least five points on such a line. Since any witness contains at most two additions, any witness with additions is on one of the 18 original rich lines.

The origin cannot be an addition. Its only original rich lines are the three central lines, each with three original points. With fewer than those three retained points, the line has at most four points even allowing two additions. With all three retained, it needs two additions and has five points. Only its endpoints can rotate there, and the retained points straddle the origin. Every other external point lies on at most two original rich lines. Thus the sum of the selected rich incidences over nine additions is at most 18.

For a retained old pivot on an original line with old score \(d\) and \(r\) additions on it, allow each of the \(9-r\) off-line additions either side. Take the minimum magnitude at least three among the resulting off-line scores. Enumerate the orders of the new points interleaved with the retained old points to see which old and new pivots can be served together. The hard retained points have no witness with zero or one addition.

A line with one addition therefore serves at most one target among the hard retained points and the additions. A line with two additions and three or four retained points serves at most two targets, by the parity of its off-line difference and its endpoint ranks. A line with two additions and five retained points serves at most four. If \(h\) is the number of hard old points and \(b\) is the number of fully retained five-old lines, this requires \(h+9\le18+2b\). A dynamic program then keeps exact hard-old pivot masks and an upper count of new pivots for every incidence total. Of the 18,102 deletion representatives, 184 pass. The possible incidence totals are 16, 17 and 18.

For a support vector of incidence total \(I\), exactly \(18-I\) additions have a single selected rich incidence, and \(I-9\) have two. A point with two incidences is the exact finite intersection of its two selected lines. Choose a support for each free point and subtract that incidence from the line's demand. Match the remaining demands by pairs of selected lines that intersect outside the original set and away from the origin. Since each such crossing has exactly two rich incidences, these placements exhaust the pair incidences.

At incidence totals 16, 17 and 18, there are 8, 142 and 1,565 support vectors respectively. These give 61,707 fixed layouts, 2,581 with one free point and 92 with two free points after imposing general position on the known additions. The old-line inequality leaves 392, 23 and 3 layouts respectively. Full determinant checks, exact one-carrier insertion, and the exact two-carrier checks for any remaining distinct carriers reject every layout. [Verifier](fifteen_general15.py) · [Replay](fifteen-general.log)

The same proof also covers a witness assignment whose selected lines all carry at most two additions, while permitting incidental triples among the additions. Run the verifier with `--allow-incidental` to drop the general-position filter from the placements. The counts become 63,418 fixed layouts, 2,581 one-free layouts and 92 two-free layouts, all excluded. [Replay allowing incidental triples](fifteen-incidental.log)

```sh
python3.12 -B research-round-16/geometry/fifteen_general15.py
```

The same bound of two now holds when the additions have no four collinear points and at most five actual collinear triples. [One selected triple](fifteen-single-triple15.md) · [Two selected triples](fifteen-two-triples15.md) · [Three through five selected triples](fifteen-three-triples15.md)
