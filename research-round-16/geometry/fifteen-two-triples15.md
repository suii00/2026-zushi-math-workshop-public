# Fifteen retained points and two selected triple lines

Retain fifteen of the 21 original Table 3 points and add nine outside the original set. Assume every determined line has absolute open-side imbalance at least three. A pivot that changes sign on rotation must use a line with at least five points. Choose one such line for each pivot and consider the case where exactly two distinct chosen lines carry three additions each and every other chosen line carries at most two.

The thin, mixed, and rich branches below exclude this possibility. Combined with the zero- and one-selected-triple checks, this gives an imbalance of at most two whenever the nine additions have no collinear quadruple and at most two actual collinear triples.

Each selected triple line contains at least two retained points. It is called thin if it contains exactly two original points, and rich if it contains at least three. Other selected lines containing additions must be original-rich. Every fresh point except the origin lies on at most two original-rich lines. The origin cannot be a pivot on a line containing at most two additions. A line through it is either too short or contains the old central points on both sides of the origin. An origin witness therefore has to be a selected rich triple line retaining its two central points on the same side of the origin.

The hard-old calculation drops points already rotatable using at most one addition. A selected support needed only for those points can be dropped in this calculation. The replay for at most one selected triple covers the cases where this drops one of the two triple lines. [One selected triple, with incidental collinearity](fifteen-single-triple15.md#an-additional-incidental-triple)

## Two thin lines

Both selected thin lines miss the origin and contain at most one external rich-rich intersection each. With disjoint triples, the six additions on the two lines contribute at most eight rich incidences, and the other three at most six. For a shared triple pair, let (x) be the common addition and (h) the number of potential rich-rich intersections on the two axes. The finite original-thin catalogue verifies (h+r(x)le 2), where (r(x)) counts the original-rich lines through (x). The four additions on the axes distinct from (x) contribute at most (4+h) rich incidences, the other four at most eight. The selected-rich incidence cap is therefore 14 in both cases.

Each thin triple contributes at most two eligible pivots. A selected rich line with (rle 2) additions contributes at most (r) hard-old or new pivots, with a bonus of at most two when all five original points are retained. Old rotations using zero or one addition give the hard-old mask. The incidence dynamic program selects both thin lines and their possible old masks and fresh counts, then combines the roles of the rich lines. It leaves only rich incidence counts 12, 13, or 14.

The placement step tries both shared and disjoint triples and each choice of whether to include the available rich-rich intersections. After charging these fixed points on the selected lines, every remaining point carries only one or two selected incidences. The latter are found by matching pairs of lines at finite fresh intersections. Screening the resulting layouts with old determinants leaves 99 fixed and 58 one-free disjoint layouts, and 103 fixed and 53 one-free shared layouts. The exact fixed and one-carrier tests exclude them all.

Across all 18,102 deletion-orbit representatives, the replay checks 16,661,193 support lists. The disjoint branch has 263,645 fixed, 6,943 one-free and 21 two-free layouts. The shared branch has 416,077 fixed, 13,757 one-free and 63 two-free layouts. The verifier permits additional incidental triples. [Verifier](fifteen_two_thin_triples15.py) · [Seven-shard replay](fifteen-two-thin-triples.log)

```sh
python3.12 -B research-round-16/geometry/fifteen_two_thin_triples15.py
```

## Two rich lines

The rich incidence cap is 18 without the origin. With the origin, all three central incidences are charged to the count even if a central line was not selected, yielding a cap of 19. Try each central triple witness that could rotate the origin and require the origin's actual position among its retained points to be eligible. Each rich triple allows up to four hard-old or new pivots. The dynamic program selects exactly two rich triples and leaves (I=18) without the origin and (I=18,19) with it.

The replay checks 40,098 supports in the ordinary case, producing 12,975 disjoint and 21,289 shared layouts, and 358 supports with the origin, producing 380 disjoint and six shared layouts. All are fixed after the intersection matching. Four disjoint and ten shared layouts survive the old determinants, and every one fails on another determined line. [Verifier](fifteen_two_rich_triples15.py) · [Seven-shard replay](fifteen-two-rich-triples.log)

```sh
python3.12 -B research-round-16/geometry/fifteen_two_rich_triples15.py
```

## One rich and one thin line

The three additions on the thin line contribute at most four rich incidences. The other six contribute at most twelve, with a bonus of one if the origin is included. In the origin branch its only possible witness is the rich triple. The dynamic program selects exactly one rich and one thin triple. It leaves (I=15,16) without the origin and (I=15,16,17) with it.

The replay checks 1,846,107 supports without the origin. The disjoint layouts number 118,075 fixed and 2,480 one-free, and the shared layouts number 228,737 fixed and 5,969 one-free. With the origin, 12,900 supports produce 197 disjoint and 242 shared layouts, all fixed. The old determinants leave 31 fixed and 46 one-free disjoint layouts, and 113 fixed and 87 one-free shared layouts. Every one fails the final completion test. [Verifier](fifteen_mixed_triples15.py) · [Seven-shard replay](fifteen-mixed-triples.log)

```sh
python3.12 -B research-round-16/geometry/fifteen_mixed_triples15.py
```
