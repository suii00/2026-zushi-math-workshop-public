# Fifteen retained points and selected triple lines

Take fifteen original Table 3 points and nine additions outside the original set. A rotation witness at discrepancy three needs at least five points on its line. Suppose the witnesses can be chosen with three three-addition supports and all other supports containing at most two additions. Let \(e\) be the number of chosen triple supports that contain exactly two original points. These are the thin axes. The other supports that contain additions are original-rich.

The four cases by thin-axis count exclude these choices of witnesses. Along with the [checks for at most two selected triples](fifteen-two-triples15.md), this proves that an imbalance of three is impossible whenever the nine additions have no four collinear points and at most three actual collinear triples.

## Rich incidence cap

Fix the thin axes and write \(I\) for the selected rich incidence count. If the origin is present, charge all three of its central incidences and put \(o=1\). Otherwise put \(o=0\). The baseline capacity before requiring any thin-axis incidences is \(18+o\). The origin must be a pivot on a rich triple witness and is never on an original thin axis.

An exterior point of a selected thin axis is distinguished if it lies on several selected thin axes or if it lies on two original-rich lines. All other thin-axis additions consume one thin slot and contribute at most one rich incidence, costing at least one against the baseline capacity of two. There are \(3e\) thin slots. A distinguished addition on \(a\) of the thin axes and \(r\) original-rich lines uses \(a\) of those slots at a cost of \(2-r\), improving the baseline loss of \(3e\) by \(a+r-2\). Allowing every positive improvement gives

\[
I\le 18+o-3e+\sum_{p}\max(0,a(p)+r(p)-2).
\]

The distinguished candidates are obtained by intersecting two thin axes or intersecting two original-rich lines on a thin axis. The exact coordinate catalogue gives the following maxima. Add \(o\) if the origin is present.

| Thin axes | Candidate axis sets | Maximum \(I\) with \(o=0\) |
| ---: | ---: | ---: |
| 0 | 1 | 18 |
| 1 | 135 | 16 |
| 2 | 9,045 | 14 |
| 3 | 400,995 | 12 |

The verifier uses the actual axis-set cap before trying a placement. At equality, every positive bonus in the cap formula is attained, so every original-rich line through such a point must be a selected support. The universal bounds can be replayed with `--verify-caps`. The role census combines old hard masks and new-pivot counts, selecting exactly \(3-e\) rich triples. With the origin, at least one selected central triple must permit the origin to rotate. The geometry then tries exactly which distinguished points are added, along with the origin if present. After those points are charged, all remaining additions have one or two selected incidences. Two-incidence points are the finite fresh intersections in a pairing of the remaining support slots. Old determinants screen the resulting layouts before the full fixed or carrier calculation.

[Cap and role census replay](fifteen-three-triple-census.log)

## All three supports rich

The role census rules out the origin-free branch. With the origin, it leaves \(I=19\) across 112 deletion-and-origin-witness choices. The 580 supports give seven fixed layouts. A line determined by two retained old points excludes each layout. [Verifier](fifteen_three_triples15.py) · [Replay](fifteen-three-rich-triples.log)

```sh
python3.12 -B research-round-16/geometry/fifteen_three_triples15.py --thin 0
```

The same role dynamic program excludes four, five, or six selected rich triples without any selected thin triple. Seven are impossible because they would already use 21 rich incidences. Thus the original-rich branch covers every number of selected three-addition lines when no selected witness carries four or more additions. [Zero, one](fifteen-single-triple15.md) · [Two](fifteen-two-triples15.md#two-rich-lines) · [Three through six](fifteen-three-rich-triples.log)

## One thin support among at least four triples

With exactly one thin triple support the rich incidence cap is 16 without the origin and 17 with it. At four triples the role census requires the origin and \(I=17\). The 59 support vectors leave no geometric layouts. Five and six triples are excluded by the role census alone, and seven would require at least 18 rich incidences from the six rich triples. [Replay](fifteen-one-thin-many-triples.log)

## Three triples with one or two thin supports

With one thin support, the role census leaves \(I=16\) without the origin and \(I=16,17\) with it. The replay checks 35,665 supports and 28,491 fixed layouts. The old-line screen leaves 14 layouts, all without the origin, and each fails on another determined line. [Four-shard replay](fifteen-three-triples-thin1.log)

With two thin supports, the incidence counts are 13 and 14 without the origin and 13 through 15 with it. The replay checks 207,114 supports, 161,937 fixed layouts and 1,247 one-free layouts. The old-line screen leaves 27 fixed and four one-free layouts. Every one fails the full test. [Four-shard replay](fifteen-three-triples-thin2.log)

## All three supports thin

The origin is absent. The role census leaves rich incidence counts 10, 11, and 12. The replay checks 352,829 supports, 183,282 fixed layouts and 1,170 one-free layouts. Just nine fixed layouts survive the old-line screen. Each has another determined line of imbalance below three. [Exact replay](fifteen-three-triples-thin3.log)

## Two thin supports among at least four triples

The rich incidence cap is 14 without the origin and 15 with it. Four chosen triples give 3,153 supports and 3,024 fixed layouts. Each layout fails an old determinant. Five chosen triples require the origin and \(I=15\). No support survives the equality constraints from the incidence cap. The role census excludes six and seven chosen triples. Eight would need six rich triples, already exceeding the cap. [Replay](fifteen-two-thin-many-triples.log)

## Three thin supports among at least four triples

The rich incidence cap is 12 without the origin and 13 with it. Four chosen triples give 124,339 supports and 7,750 fixed layouts. Three layouts survive the old determinants and fail the full test. Five chosen triples give 89 supports and 24 fixed layouts, all failing the old determinants. Six chosen triples leave no support satisfying the cap conditions, and seven are excluded by the role census. Eight would require at least 15 rich incidences. This completes every case with at most three thin triple supports, regardless of the number of rich triple supports, when all selected supports carry at most three additions. [Replay](fifteen-three-thin-many-triples.log)

## Incidence bounds for more thin axes

The same positive-bonus formula gives rich incidence bounds \(11+o\), \(10+o\), and \(9+o\) for four, five, and six selected thin axes. To certify these bounds, join two thin axes in a graph when they belong to the same candidate positive-bonus site. Each site's positive contribution belongs to one connected component of the chosen induced subgraph. Enumerate the connected subsets by adjoining adjacent axes. The largest component bonuses for sizes one through six are \(1,1,3,5,7,9\). Maximizing the sum over component sizes gives upper bonuses \(1,2,3,5,7,9\), which can be inserted in the incidence formula. The 99 positive sites have thin/rich multiplicities \((1,2),(2,1),(3,0),(3,1)\) with counts \(9,42,45,3\). [Connected-set verifier](fifteen_thin_incidence15.py) · [Replay](fifteen-thin-incidence.log)

No external point lies on four original thin lines. Nine additions supplying \(3e\) thin incidences must therefore include at least \(3e-18\) points incident to three selected thin axes. The verifier enumerates the unions of that many distinct triples of axes among the 48 possible three-thin intersections. No eight- or nine-axis set satisfies this requirement, and ten axes would need more than 27 thin incidences. Seven axes leave 3,078 candidate sets and give \(I\le7+o\). [Degree-three replay](fifteen-thin-incidence.log)

## Seven thin triple witnesses

Of the 3,078 possible seven-axis sets, 3,072 have three available triple intersections and six have four. Every addition must belong to one of the seven axes. An addition outside their union would leave eight points to provide 21 incidences and would require at least five triple intersections. If exactly three triple intersections are used, the other six additions each lie on two axes. If four are used, four other additions lie on two axes and the remaining addition has a specified single carrier.

The replay matches all the two-incidence slots after fixing the three or four common points. It obtains 2,499 fixed layouts and three one-carrier layouts. Each selected thin witness needs off-line difference of magnitude exactly three, since it has exactly five points on the line. For every compatible old deletion set, at least one of the seven selected determinants fails that necessary test, even allowing the last point either side. This excludes seven witnesses even when other witnesses carry four or more additions. [Geometry-first verifier](fifteen_seven_thin15.py) · [Replay](fifteen-seven-thin-triples.log)

## Exactly four triples, all thin

The origin is absent and the role census leaves rich incidence counts from 8 through 11. For a four-axis group, the incidence bound can be checked by combining the positive bonuses required for its minimum incidence total. Requiring at least two, three, four, or five bonus units leaves respectively 360,807, 13,977, 198, or three axis sets before the retained-old restrictions. Groups with fewer required bonus units can be enumerated directly. The four-shard replay checks 280,696 supports, giving 4,271 fixed layouts. Each fails an old determinant.

Together with the other thin-axis counts, this gives imbalance at most two when the nine additions have no collinear quadruple and at most four actual collinear triples. [Replay](fifteen-four-thin-triples.log)

## Four thin supports and one rich support

Five selected triple lines with four thin axes have rich incidence cap 11 without the origin and 12 with it. The replay checks 52,948 supports. Four fixed layouts occur, all with the origin absent. Each fails an old determinant. [Three-shard replay](fifteen-four-thin-five-triples.log)

## Exactly five triples, all thin

The origin is absent and the rich incidence cap is 10. The role census leaves rich incidence counts from 6 through 10. The replay checks 102,046 supports. Three fixed layouts occur and each fails an old determinant. This completes the bound of two when the additions have no collinear quadruple and at most five actual collinear triples. [Three-shard replay](fifteen-five-thin-triples.log)
