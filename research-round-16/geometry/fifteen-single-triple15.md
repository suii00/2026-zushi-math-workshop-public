# Fifteen retained points and exactly one new collinear triple

Retain fifteen of the original Table 3 points and add nine outside the original set. Suppose exactly three additions are collinear on one line and there is no other collinear triple of additions. Then a determined line has absolute open-side imbalance at most two.

If the triple line does not occur among the selected rotation witnesses, every selected line carries at most two additions. The general-position proof with its placement restriction relaxed covers that case. [Proof with incidental collinearity](fifteen-general15.md)

Otherwise call the selected triple line \(R\). It needs at least two retained old points because a witness at imbalance three needs at least five points. Thus \(R\) is an original determined line. Every other witness containing an addition is an original rich line carrying one or two additions. If the origin is added, its selected witness must be \(R\), a central rich line. Every other possible line through it has too few points or has the retained central points on both sides of the origin. The central line \(R\) must retain exactly two original points on the same ray from the origin, as only the two endpoints can rotate on a central line with five or six total points.

Let \(I\) count selected rich incidences, also charging the compulsory incidence of the origin on each central line if it is added. If \(R\) is rich, there are at most 18 such incidences without the origin and at most 19 with it. If \(R\) is thin, it misses the origin and contains at most one external intersection of rich lines. Its three additions therefore contribute at most four rich incidences, and the remaining six at most twelve, giving \(I\le16\). The old-ray order and off-side sign bounds give hard-old masks and new-pivot counts. The incidence dynamic program places exactly one three-addition witness, either a rich one within the state or a thin one added separately. It leaves rich cases with \(I=17,18\) without the origin, rich cases with \(I=19\) with the origin, and thin cases with \(I=14,15,16\).

With a rich \(R\), fix the origin if present and subtract it from all its selected lines. Every other addition has at most two selected incidences. With a thin \(R\), try whether its unique rich hub is used, if it has one. Once that possible point of degree three is accounted for, every remaining addition again has one or two selected incidences. All possible placements of the two-incidence points are obtained by matching pairs of supporting lines at finite fresh intersections. The incidence counts leave at most two one-incidence points on prescribed carriers.

The verifier enforces the required unique triple among the fixed locations, screens with the original old-line determinants, and then tests all fixed lines or exact one- and two-carrier completions. For rich triples it checks 94,087 fixed and 5,440 one-free layouts. For thin triples it checks 364,296 fixed, 29,494 one-free and 261 two-free layouts. All are excluded. [Verifier](fifteen_one_triple15.py) · [Complete replay](fifteen-single-triple.log)

```sh
python3.12 -B research-round-16/geometry/fifteen_one_triple15.py
```

## An additional incidental triple

The same support counts apply as long as the chosen rotation witnesses contain exactly one three-addition line and every other witness carries at most two additions. The matching can permit collinear triples away from the chosen line. This includes the case of two actual collinear triples, only one of which is used as a witness.

The relaxed run checks 96,733 fixed and 5,459 one-free layouts when the selected triple is rich. For a thin selected triple it checks 369,128 fixed, 29,819 one-free, and 261 two-free layouts. The old determinants leave 64 and 92 on the rich branch and 286, 303, and 8 on the thin branch. The exact completion tests exclude them all. [Four-shard replay](fifteen-one-plus-incidental.log)

```sh
python3.12 -B research-round-16/geometry/fifteen_one_triple15.py --allow-incidental-triple
```
