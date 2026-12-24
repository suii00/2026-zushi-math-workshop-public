# Two selected nonrich four-point axes and one selected triple

Take sixteen original and eight new points. Four new points lie on each of two selected axes $U,V$, with shared point $X$. Write $P$ for the new point outside them. Assume both axes contain at most two of the original twenty-one points, and exactly one selected line $R$ contains three new points. It contains $P$, $A=R\cap U$ and $B=R\cap V$. Then some determined line has open-side difference at most two. Every selected four-new axis must contain a retained old point. An original rich four-axis is covered by a [separate calculation](sixteen-shared-one-rich-triple15.md).

## Required rich incidences

For a fresh point $p$ let $q(p)$ count original rich lines through it. There are 76 possible fresh points with $q\ge2$, called hubs below. Only the origin has $q=3$. An original thin line contains at most one hub. A nonoriginal line through an original old point contains at most two hubs. Among lines through two hubs there are only 33 nonrich axes containing one original point. These counts follow by intersecting the 18 rich lines and joining pairs of exterior intersections. [Original incidence catalogue](Incidence15.lean)・[One-original-point axes](sixteen_disjoint_four_census15.py)

Let $I$ count the fresh incidences on the selected rich lines, also charging the one compulsory origin incidence on each unused original central rich line when the origin is present. It is bounded above by $\sum_p q(p)\le13+[O\text{ present}]$: all but $P$ belong to the two nonrich axes, so at most five distinct hubs are available. A deletion-specific count also gives
$$I\ge13\quad\text{if }R\text{ is rich},\qquad I\ge10\quad\text{if }R\text{ is thin}.$$
For each original rich line enumerate the ordered positions of the new points (at most two, except for $R$) and all admissible signs of those off it. A dynamic program accumulates rich incidences, whether a rich triple was selected, whether the origin has a witness, and the maximum sum of eligible hard-old and new positions. It allows counting a pivot on different lines more than once. The axes $U,V$ have only two eligible end positions apiece, as they contain five or six points in total. If an axis must serve the origin, one of these slots is reserved for it. When $R$ is thin its eligible count is added separately. Discard states failing to cover the hard and new pivot totals. Run this calculation on all 6,783 old deletion orbits. [Program](sixteen_shared_four_one_axes15.py)

## Determining the axes

For rich $R$ and no origin, $I\ge13$ requires five occupied hubs, each axis containing two and $P$ the fifth. All new points must have positive rich incidence. With the origin present at least four hubs are required, so at least one four-axis contains two, and each contains at least one. In fact a hub-free axis would contribute at most four, the three exclusive positions of the other at most five plus the origin bonus, and $P$ at most two plus the same single origin bonus. The total is at most twelve. Enumerate each axis through an old point and a hub. Exclude $X,A,B$ from the other positions and maximize the remaining incidences on each carrier. Only 2,496 axis triples survive, all with the origin.

For thin $R$, first locate every axis that is original, that contains an occupied hub, or whose intersection with $R$ has positive rich incidence. In the latter case $A$ or $B$ is the intersection of $R$ with one of the 18 rich lines and pins the axis together with a retained old point. If neither axis is located this way, $A,B$ have zero incidence, there are no hubs on $U\cup V$, and even a hub at $P$ cannot reach ten. If only $U$ is initially located and $q(X)>0$, intersect $U$ with each rich line, then join that hit to a retained old point to obtain $V$.

The only residual possibility would be an unlocated $V$ with $q(B)=q(X)=0$ and no occupied hubs on $V$. Its two other exclusive positions contribute at most two. The three positions exclusive to $U$ contribute at most five and $P$ at most two, plus the single possible origin bonus. To reach ten requires the origin, two hubs among the three exclusive positions on $U$, and a hub on $R$ at $P$. Since $R$ is thin and already carries its hub at $P$, $A$ must have rich incidence exactly one. The origin is thus a hub on $U$. No such pair of original lines and axes exists: check the nonrich axes through the origin, another hub and an old point against the thin rays through a hub. None has the required single-rich intersection.

## Placing the five remaining points

Once $U,V,R$ are known, $X,A,B$ are fixed. Pick two remaining points on each four-axis and one on $R$. Each can be a specific intersection with another original rich line, or a free point on its carrier. The latter has no additional rich incidence beyond its carrier. Keep every combination that can reach the bound on $I$ and use that deletion's necessary incidence count. For each selected support require both the absolute off-line margin of at least three and an axial rank capable of changing its sign. Check every retained old secant. Resolve any remaining free point by exact insertion on its entire carrier. [Insertion over all real positions](collinear-insertion.md)

| Triple ray | Fixed carrier triples | All eight new points fixed | One free | Two free | Feasible |
|---|---:|---:|---:|---:|---:|
| Rich | 2,496 | 525,315 | 1,182 | 0 | 0 |
| Thin | 56,898 | 20,997,765 | 51,549 | 96 | 0 |

For thin rays the retained-line checks leave 750 deletion/layout pairs with no free point and 30 with one. All fail. For rich rays the corresponding counts are 10,558 and 785. [Replay output](sixteen-shared-one-short-axes.log)

```sh
D=research-round-16/geometry
python3 -B "$D/sixteen_shared_four_one_axes15.py" rich
python3 -B "$D/sixteen_shared_four_one_axes15.py" thin
```
