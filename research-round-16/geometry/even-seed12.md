# Integer coordinates for an everywhere-unbalanced set of each even size at least twelve

An integer affine image of the 12-point Alon configuration is

\[
\{(-12,0),(-6,0),(-3,1),(0,0),(3,3),(6,-2),
(6,0),(6,4),(6,6),(9,-3),(9,9),(12,-6)\}.
\]

The existing rational reconstruction of Figure 1(c) scales to these coordinates by multiplying both coordinates by three. Its 36 determined lines have absolute differences 2, 4, 6, 8 and 10 on respectively 12, 6, 9, 6 and 3 lines. Pinchasi records the 12-point example and states that it gives arbitrarily large examples with minimum two. [Alon's configuration in Figure 1(c)](https://arxiv.org/html/2506.00224v1#S1.F1) · [Earlier rational reconstruction](../../research-round-2/geometry-graphs/balance.py) · [Pinchasi, p. 416](https://link.springer.com/content/pdf/10.1007/s00454-003-2826-8.pdf#page=2)

For any nonnegative integer $t$, add $(12+j,0)$ and $(-12-j,0)$ for $j=1,\ldots,t$. The line $y=0$ has five old points above it and three below. The finite intersections of the other old lines with $y=0$ have $x$-coordinates between $-12$ and $54/5$. Each nonparallel old line therefore receives $t$ new points on each side. For an old parallel line, the side toward $y=0$ already has at least seven old points because the old points on and beyond that line lie on one open side of $y=0$. The same side receives all the new points. Every new line besides $y=0$ joins one new point to one old point off the axis. Its side toward the middle of $y=0$ contains at least seven old points and at least $t$ new points. It has exactly two points on the line, so its absolute side difference is at least four. The axis itself retains difference two. Thus the formula gives minimum exactly two for every even size at least twelve. [Exact integer verifier](even_seed12.py) · [Sample replays](even-seed12.log)

Conlon and Lim already use equal additions on the two rays of a line to extend their odd example. The uniform argument applies to any seed with a determined carrier whose sides each contain at most half of the seed. For an even seed the median two ranks can be tied by rotating the projection through a half turn, so there is a determined carrier with at most $n/2-1$ old points on either open side. [Conlon–Lim, §1](https://www.its.caltech.edu/~dconlon/pseudolines.pdf#page=1)

```sh
python3 -B research-round-16/geometry/even_seed12.py
```
