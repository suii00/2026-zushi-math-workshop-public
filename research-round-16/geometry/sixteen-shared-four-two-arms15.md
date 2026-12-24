# Two ordinary hard supports with mixed four-new carriers

Two four-new lines U and V share an addition. Two selected three-new lines meet at the outsider P. Suppose exactly two additional lines serve as two-new witnesses of hard old pivots, and both avoid P. Every 16-old/8-new placement of this kind has a determined line with open-side difference at most two. Here each ordinary hard line meets both axes at exclusive additions and contains at least three retained old points. When both axes are original secants, or both contain at most one retained point, the result follows from the prior checks. For the mixed case take V through two retained points and let U be any line outside the 153 original secants. It may contain no retained point. [Two original carriers](sixteen-shared-four-carriers15.md) · [Two sparse carriers](sixteen-shared-four-two-sparse15.md)

For V and the two rich hard lines, locate both arm intersections on V. The two triple lines meet V at distinct exclusive points. If the arm intersections are distinct, at least one of them must coincide with a triple intersection, because V has only three exclusive slots. If they coincide, consider every possible pair of triples. Next assign the hard arms to the three exclusive slots on U. Each arm assigned to a triple slot gives an anchor at a known intersection, and both arms sharing the third slot make that slot an anchor. Two distinct anchors fix U; a single anchor leaves a pencil. There are 195,681 possible groups of V, arms and triple lines with some sparse-axis assignment.

At each known old pivot of V, the arms and the triples, record the ray difference from the retained and located fresh points. Each unknown on-line point can change it by at most one. Allocate the unknown off-line points independently to the two sides and take the smallest allowed absolute side difference of at least three. A hard pivot can only be served if its upper ray difference exceeds that minimum. Both ordinary arms must have at least one eligible hard pivot. The retained original points are tested individually in deletion bit sets.

At most one hard pivot can remain outside the five original lines, because any such pivot must lie on U. Testing with P and the located exclusive points on V reduces the group count to 452. Adding the sparse-axis anchors leaves 473 slot assignments, all pencils. Exactly 2,845 deletion/assignment pairs have one forced old pivot on U. Another 80 have none. In every surviving assignment all three exclusive V slots and all but the pencil direction on U are fixed.

When a hard pivot is forced, U joins it to its fresh anchor. When none is forced, sweep the real pencil at every event and interval. Its three moving intersections lie on fixed carriers, so the same complete orientation partition as for three ordinary arms applies. For each valid sample, keep the lines determined by the sixteen retained points and the five stationary additions. There are 2,598 valid fixed directions and 60,416 pencil samples counted with deletions. In each case one of these lines already has final open-side difference at most two after counting all eight additions. [Pencil event proof](sixteen-shared-four-three-arms15.md)

Run from the repository root

```sh
python3 -B research-round-16/geometry/sixteen_shared_four_two_arms15.py
```

[Replay output](sixteen-shared-four-two-arms.log)
