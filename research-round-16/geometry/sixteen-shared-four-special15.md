# Two ordinary hard pair lines and one through the exterior point

In the shared four/four configuration with two selected triple lines, suppose two selected lines containing exactly two additions serve hard old pivots and avoid the exterior addition P. Suppose a third selected line containing exactly two additions serves a hard old pivot and passes through P. Every placement then has a determined line with absolute open-side difference at most two. The two four-new axes and all additions may have arbitrary real coordinates. [Configuration and rotation requirements](sixteen-shared-four-three-arms15.md)

The two ordinary hard lines and the special line through P each contain at least three retained points. The two selected triple lines are original secants and meet at P. Their two exclusive slots on each four-new axis cannot lie on the special line, since that line meets each triple line only at P. The other addition on the special line is therefore the unused exclusive slot on U, the unused exclusive slot on V, or their common point X. Enumerate these three alternatives and all pairs of ordinary hard lines.

Choose U to contain a retained old point, as required for at least one four-new witness. For each axis assign each of the two ordinary arms to one of its three exclusive slots. This always gives at least one fixed anchor on the axis. An arm at a triple slot is fixed by intersection with its corresponding triple line. If both arms occupy the third slot, that slot is their intersection. If only one anchor fixes U, join it to each original point. Compute X immediately whenever the special line passes through X. On V, two anchors determine its line and a single anchor leaves a real pencil. Cases where U and V are both original secants are already excluded. [Two original carriers](sixteen-shared-four-carriers15.md)

The check finds 1,125,090 full fixed placements and 288 with one free axial point. Of the pencil templates, 1,122 completely locate the moving points once the direction is chosen and nine leave one point free on the fixed U carrier. The pencil sweep uses the same determinant events as for three ordinary arms. In the nine templates one may already use all base secants with the necessary lower threshold two. For the extra free point, the allowable signs on original secants are sampled on the fixed U. These cuts are independent of the pencil direction, and the other additions have constant sides on each pencil cell. This gives a necessary test on the whole cell even with that second freedom.

The pencils produce 842,064 full and 6,027 one-free samples. No sample and no one-free fixed case passes the original-line and rotation tests. Exactly 231 full fixed deletion/placement pairs survive them. Every one has a determined secant with difference at most two. [Deletion and pencil checker](shared_four_placements15.py)

Run from the repository root

```sh
python3 -B research-round-16/geometry/sixteen_shared_four_special15.py
```

[Replay output](sixteen-shared-four-special.log)
