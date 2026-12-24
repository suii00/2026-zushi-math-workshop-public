# Sharp minimum sizes for symmetric supersets of Table 3

The 21 original points admit a reflected superset first at size 33, a half-turn symmetric superset first at size 37, and an order-three symmetric superset about a different center first at size 49. These are statements about containing all 21 old points, independent of the minimum side difference. The coordinates below are the normalized rational coordinates, with Euclidean metric $3x^2+y^2$. [Original coordinates](https://arxiv.org/html/2506.00224v1#A3) · [Exact verifier](all_original_symmetry15.py) · [Replay](all-original-symmetry.log)

| Symmetry | Minimum size | Example achieving it |
| --- | ---: | --- |
| Reflection | 33 | Union with the reflection across $x=0$ |
| Half-turn | 37 | Union with the half-turn about $(-1,1)$ |
| Order-three rotation about a different center | 49 | Union of the three images under $p\mapsto R(p)+(1,0)$ |

Here $R$ is the original order-three rotation about the origin. A reflection pairs at most nine original points with original points, and a half-turn pairs at most five. These maxima were found by checking perpendicular bisectors of old pairs and all old-point sums. A reflection fixing all overlapping points has overlap at most five by collinearity. Each displayed union attains the size given by its overlap.

An order-three rotation about a different center has the form $g(p)=R(p)+t$ with $t\ne0$, allowing the inverse rotation to choose the indicated orientation. Since $R(A)=A$, the orbit union of the originals is $A\cup(A+t)\cup(A+t+R(t))$. The three pairwise intersections have the same size, by applying $g$. If there is no overlap, the union contains 63 points. Otherwise $t$ is a nonzero difference of old points. Exact evaluation of that finite list gives union size at least 49, with equality at the shift in the table.

There is a further restriction on rotation orders in a superset of size at most 40. Such a symmetry maps at least $42-N\ge2$ original points to original points. A displacement between two of these originals and its rotated image have rational scalar product and squared norm in the original metric. The cosine of the rotation angle is therefore rational. For a rotation of order $k$, put $x=2\cos\theta$. The polynomials defined by $P_0(x)=2$, $P_1(x)=x$, and $P_{j+1}(x)=xP_j(x)-P_{j-1}(x)$ satisfy $P_k(x)=2$ and are monic for $k\ge1$. Thus rational $x$ is an integer in $[-2,2]$, leaving only orders 1, 2, 3, 4 and 6. Orders four and six have a half-turn as a power.

For size at most 32, the only possible nontrivial Euclidean symmetry is consequently an order-three rotation about the original origin. Such a rotation permits sizes congruent to zero or one modulo three, so every superset of size 23, 26, 29 or 32 has trivial Euclidean symmetry. At size 28, the order-three option can be excluded given minimum side difference at least two. [Additional 28-point obstruction](all-original28-symmetry.md)

```sh
python3 -B research-round-16/geometry/all_original_symmetry15.py
```
