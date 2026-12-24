# Two original four-new carriers and two selected triple lines

Let U and V be two of the 153 lines determined by the twenty-one original points. Four of eight additions lie on each, sharing X. The eighth addition P is outside both. If two selected triple lines go through P and one exclusive point on each axis, a determined line has absolute open-side difference at most two for every deletion of five original points and every real placement. The argument includes carriers determined by original points no longer present in the retained sixteen.

The two selected triple lines must each contain two retained points. Enumerate the unordered pair of carriers and the unordered pair of triple lines, requiring all six intersections to be finite, fresh and distinct. The six fixed additions are X, P, and the four carrier/triple intersections. There remains precisely one free addition on U and one on V. This gives 27,956,916 possible six-point layouts. Each is tested against the 6,783 representatives of the order-three deletion symmetry.

For each selected triple, all three new positions are fixed. The two other movers lie off it because its intersections with the carriers are already occupied. Allow their signs to be independently positive or negative and require that the triple can have a rotation witness. If P lies on no original rich line apart from the selected triples, P must rotate on one of them. Its ray difference is known from the order of the two other new points and the retained points on that triple. A different selected witness for P would need at least three retained points and a rich line, since it can contain at most two new points.

Original lines with at least two retained points give a screening test for each mover. Even allowing the other mover either sign, the first mover must bring each current absolute imbalance to at least two. On each carrier, cut at its intersections with the original lines. An interval has constant signs and at each cut the meeting lines have sign zero. Prefix and suffix intersections of deletion bit vectors test all intervals and singleton cuts. These preliminary checks leave 135,081 layouts, comprising 2,168,046 layout/deletion pairs.

For the final test, construct all lines determined by the twenty-one originals and the fixed six additions. In each deletion keep only lines containing at least two of the sixteen retained and six fixed points. Let d be their current signed imbalance. If d=0, the two movers cannot bring its absolute value to three. If |d|=1 each mover must lie strictly on the side of sign d. If |d|=2 each must be on that side or the line. These initial constraints yield an interval of possible cells for each mover, with singleton cuts included.

Enumerate the cells of the shorter interval. For a chosen cell the first sign is fixed on every base line. If its addition gives a signed imbalance w with |w|≤1, that cell cannot work. If |w|=2 the other mover must be strictly on the side of sign w. If |w|=3 it may also be on the line. Larger differences impose no constraint. All these restrictions are intervals on the second carrier. None of the 2,168,046 layout/deletion pairs admits compatible cells. Since testing only lines already determined is a necessary condition, this excludes every real completion.

Run from the repository root

```sh
python3 -B research-round-16/geometry/sixteen_shared_four_carriers15.py
```

The driver obtains the original coordinates and deletions from the existing checkers, builds the C++17 verifier in a temporary directory and runs the full search. The output is in `sixteen-shared-four-carriers.log`. The option `--rich-only` checks just the pairs of original rich carriers. The verifier orders rational cuts exactly, using a continued-fraction comparison if a cross-product would exceed the signed 128-bit integer range.
