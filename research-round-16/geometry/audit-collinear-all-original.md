# Independent audit of collinear additions to all 21 Table 3 points

For even total size the independent calculation excludes minimum difference two. For odd total size it excludes minimum difference three. It treats any number of additions on a single real line and keeps all 21 originals. The finite computation enumerates carrier signs and possible ranks of occupied intersection points. [Independent verifier](audit_collinear_all_original15.py) · [Even-total output](audit-collinear-all-original-even.log) · [Odd-total output](audit-collinear-all-original-odd.log)

## Necessity of the rank constraints

For even total size the signed open-half-plane difference at a generic line through a fixed point is odd, and a half-turn reverses its sign. Some determined line through that point has ray difference $|T|>|D|$, with $D$ the signed difference off the line. For odd total size, a generic difference may be zero. If all generic differences through the point were zero, the two adjacent differences $D+T$ and $D-T$ would vanish at each determined line through it, so $D=0$. Otherwise start at a nonzero generic sector and take a half-turn. At a crossing where the generic sign can pass through zero, $|T|\ge |D|$ is necessary. This gives the weaker but sufficient test in the odd-total calculation.

An old-only determined line can witness an old pivot only at an endpoint of an original five-point line. All other old-only lines have at most three points, and the interior points of a five-point line have ray difference at most two. There are six such endpoints, leaving fifteen hard old pivots. Any number on the carrier are allowed to be served there. Every other hard pivot needs a rich old line with a single addition, at its unique intersection with the carrier. A one-addition off-carrier line through only two old points has ray difference at most two and cannot serve either parity's target.

Index an occupied intersection by $u=2k+1-m$, where $m$ is the number of additions and $k$ is the number before this addition along the carrier. The index has the required parity and strictly increases between different intersections. For a rich support with $s$ old points, the old signed difference has absolute value at most $21-s$. Its final difference has absolute value at most $s-1$ in the even-total case and $s$ in the odd-total case if it serves a pivot. Since the change is $u$ up to sign, all necessary ranks satisfy $|u|\le20$ or $|u|\le21$, respectively. The dynamic program scans the fixed intersection order. For each covered-pivot mask it keeps the smallest last rank, which dominates larger last ranks with the same mask. At one physical intersection it combines the masks of rich supports that can use the same rank.

## Independent carrier sweep

Construct the old lines and their intersections using affine rational arithmetic. A nonvertical carrier is $y=mx+h$. For every fixed old point and every rich-rich intersection $(x_i,y_i)$, the corresponding cut in the intercept is $h=y_i-mx_i$. Its order relative to another intercept cut can change only at their intersection slope. The other critical slopes are directions parallel to rich lines, which control the sign with which $u$ enters the off-line difference. Thus each slope singleton, bounded interval and outer ray is sampled. For each slope, the intercept cuts are enumerated as points and open intervals or rays. Vertical carriers have their own one-dimensional arrangement of the critical abscissas.

Two nonvertical representatives with the same finite-point signs and rich-direction signs give the same tests. The finite-point signs determine the carrier's old difference and which old pivots it may serve. Together with the direction signs they determine where each carrier intersection falls in its rich line's old-point order. The order of two carrier intersections can change only where the carrier passes through the rich-rich intersection or becomes parallel to one of their lines. The signs retain both equalities, including the case where the carrier coincides with a rich line. This implementation generates and deduplicates the signs by sweeping sorted intercept values and does not use the primary dual arrangement construction.

| Total parity | Carrier classes | Fail carrier difference | No sufficient rich supports | No ordered ranks | Pass |
| --- | ---: | ---: | ---: | ---: | ---: |
| Even | 19,938 | 7,065 | 9,300 | 3,573 | 0 |
| Odd | 19,938 | 7,542 | 9,051 | 3,345 | 0 |

## Exact parity examples

The carrier $x+y=0$ has eight original points on one open side and ten on the other. The abscissas of the finite intersections with other determined lines lie between $-1172/65$ and $52/5$. The same counts and limits hold for the 22-point seed obtained by adding $P=(-4,4)$. In either case, add the pairs $(\pm(19+j),\mp(19+j))$ for $j=0,\ldots,t-1$. The old-line differences remain large enough by the two-ray extension argument. The mixed-line difference is at least three for the 21-point seed and at least four for the 22-point seed. The nonparallel line $(11,5,8)$ keeps difference two or one respectively. These give exact parity optima with all additions on one axis. [Exact 21- and 22-point seeds](SharpWitness20.lean)

```sh
python3 -B research-round-16/geometry/audit_collinear_all_original15.py 0
python3 -B research-round-16/geometry/audit_collinear_all_original15.py 1
```
