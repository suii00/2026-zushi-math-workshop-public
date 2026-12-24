# Two shared four-new lines, two triple witnesses and at most one additional hard support

Let the two four-new lines U and V share one addition X. The eighth addition P is outside them. Suppose exactly two selected triple lines pass through P with an exclusive addition on each axis. If a hypothetical counterexample assigns the hard retained pivots to U, V, the two triples and at most one further line R, this branch is impossible for arbitrary real axes.

Each triple line contains at least two retained points. Their intersection fixes P. The additional hard witness R, if used, has exactly two new points and at least three retained points, so it is an original rich line. Enumerating interleavings for the original coordinates gives hard capacities of three on each four-new axis and two on each selected three- or two-new line. There are at least ten hard retained points. With no R the total capacity is ten; with R it is twelve.

If U and V each contain two or more retained points, choose the two original triple lines and optionally R. Partition the hard pivots not covered by the union of their eligible masks between U and V, with at most three on each. Enumerate the original determined carriers through each assigned subset, checking a single four-new interleaving on the candidate axis. The two axes and two triple lines fix six fresh points. The other two are one point on each axis. If R has fewer than two of the fixed additions, it forces the missing one or two intersections with the moving carriers. Check that all forced additions are fresh, finite and distinct. The resulting 929,724 layouts all fail the located hard-pivot bound. It accounts for the order of the known points and the possible signs and rank contributions of the movers. In particular the result does not require assuming any extra general position.

If an axis has at most one retained point, the two four-new axes together can cover at most four hard points. Consequently h=10, R is present, each triple and R must cover two disjoint hard points, the axis with more retained points must cover three, and the sparse axis must cover one. Its one old point needs a pivot position, leaving at most one more pivot on that axis since it contains five points total.

The three hard old points on the supported axis V determine it. Fixed positions are P and the two exclusive additions where V meets the two selected triples. All three must rotate off the sparse axis. Five other additions still need a witness, and at least four of them must rotate off the sparse axis. On each required support, enumerate the orderings of the unfixed new positions with the fixed old and new positions. Retain only roles that witness all the assigned old points. Record the mask of eligible known new points and the count of eligible unknown new positions. Other original rich lines can have zero, one or two new points if used. Combine all these masks, maximizing the sum of unknown counts and even permitting repeated credit for the same point. None of the 76,931 candidates covers all three known new points and reaches four unknown new positions.

Run from the repository root

```sh
python3 -B research-round-16/geometry/sixteen_shared_four_two_few15.py
```

See `sixteen-shared-four-two-few.log` for counts. Combined with the [three selected triples](sixteen-shared-four-three15.md), a remaining two-triple counterexample needs at least two distinct additional lines witnessing hard old pivots.
