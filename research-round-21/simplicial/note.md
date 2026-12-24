# When halving a losing position wins in simplicial Nim

*Research note · Workshop problem 01 · 25 December 2026*

**Abstract.** A losing position with all heaps even can become winning when every heap is halved. We classify the simplicial complexes on at most four vertices for which this happens. There are just two, each consisting of a three-vertex graph and an isolated vertex. Five vertices suffice and are necessary for a connected example, even if every heap must be positive. On the three-vertex path with an isolated heap we give an infinite family that transfers to every circular game $\mathrm{CN}(n,k)$ with $k\ge2$ and $n\ge3k$. On the six-cycle with every heap positive, the least possible maximum heap before doubling is seven, with a unique witness up to rotation. We also classify two infinite families with all heaps positive on the six-cycle. The proof uses elementary strategies and small finite computations.

## 1. The question

Put a nonnegative integer heap at each vertex of a finite simplicial complex $\Delta$. On each turn decrease the heaps on a nonempty face by independently chosen positive amounts. The player unable to move loses. A **P-position** is losing for the player to move. Every other position is an N-position. On a graph complex, the allowed nonempty faces are precisely the singletons and the edges. In particular, three mutually adjacent vertices cannot be played together.

[Ehrenborg and Steingrímsson, Question 9.1, p. 30](https://www.ms.uky.edu/~jrge/papers/Simplicial_Nim.pdf#page=30) asked whether doubling preserves P-positions and whether the converse holds. [Horrocks, Question 29, p. 12](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r84/pdf/#page=12) disproved preservation and left the converse unsettled. Write $P_\Delta$ for the set of P-positions. We consider the implication

$$
2x\in P_\Delta \quad\Longrightarrow\quad x\in P_\Delta.
\tag{H}
$$

**Theorem 1.** Among all simplicial complexes on at most four vertices, precisely the following two violate (H), up to isomorphism. Each row gives an N-position $x$ whose double is P.

| Nonempty maximal faces | $x$ in order $a,b,c,d$ |
|---|---|
| $ab,bc,ac,d$ | $(4,4,5,2)$ |
| $ab,bc,d$ | $(6,1,10,17)$ |

The smallest connected example has five vertices. One has edges $ab,bc,ac,ad,ae$ and $x=(2,4,4,1,1)$.

The isolated vertex in both rows measures the Grundy value of the other component. Indeed, define $g(u)$ recursively as the least nonnegative integer missing among the values of the options of $u$. Adding an isolated heap of size $d$ gives a P-position exactly when $d=g(u)$. No move between equalities is possible. If $d>g(u)$ reduce $d$ to $g(u)$, and if $d<g(u)$ move in the component to value $d$. Thus a failure of (H) is equivalent to

$$
g(2u)=2d,\qquad g(u)\ne d.
$$

**The triangle.** The first row follows immediately from the [Jenkyns–Mayberry formula](https://doi.org/10.1007/BF01784796), given also in [Boros et al., equations (3)–(4), p. 3](https://arxiv.org/pdf/1504.06926#page=3) with $x_0=0$. If $m$ is the smallest of the three heaps, $y$ their sum minus $3m$, and $T=y(y+1)/2$, then for $m>T$ the value is

$$
T + ((m-T-1)\bmod (y+1)).
$$

For $m=6j+4$, $j\ge0$, the position $(m,m,m+1)$ has value $1$ and its double has value $4$. This gives the first row with $d=2$ and infinitely many variants. The use of this formula for disconnected complexes is already suggested by [Ehrenborg and Steingrímsson, p. 31](https://www.ms.uky.edu/~jrge/papers/Simplicial_Nim.pdf#page=31). The finite calculation below verifies the first row separately.

**The path and the connected example.** The path values in the second row are $13$ and $34$. Section 2 proves a stronger assertion for that graph. For all three examples the following complete recurrence gives a direct check. It uses the coordinate box $0\le y\le2x$, which contains all options of each of its positions.

~~~text
S = empty set
for y in the box in increasing lexicographic order:
    form all tuples obtained by strictly decreasing one entry
        or by strictly decreasing both entries of an edge
    if none of these tuples belongs to S, insert y in S
~~~

Every option occurs earlier, so induction proves that $S$ consists of exactly the P-positions of the unrestricted game in the box. [Executable check](check.py)

| Graph | Box size | P-count | One move from $x$ into $S$ | $2x\in S$ |
|---|---:|---:|---|---|
| Triangle and isolated vertex | 4,455 | 78 | $(3,4,3,2)$ | yes |
| Path and isolated vertex | 28,665 | 819 | $(6,1,10,13)$ | yes |
| Triangle with two leaves at $a$ | 3,645 | 63 | $(2,2,3,1,1)$ | yes |

The [case analysis](small-complexes.md) proves that every other complex on at most four vertices satisfies (H) for arbitrary heap sizes. This proves both minimality claims. In particular, a triangle is unnecessary, and even two edges suffice. A complex with at most one edge is a disjoint union of simplices, for which (H) always holds.

## 2. An exact slice of the path game

Write $G(a,b,c)$ for the value of the path with edges $ab,bc$, so $b$ is the middle heap. This is the three-heap version of [Auxiliary Nim](https://math.colgate.edu/~integers/ug4/ug4.pdf#page=2), whose auxiliary heap is written first in that literature.

**Theorem 2.** For $x=(6,1,c,d)$ on the path and isolated vertex, $2x$ is P and $x$ is N exactly when $d=c+7$ and

$$
c=13\qquad\text{or}\qquad c\ge10,\quad c\bmod 8\in\{2,4,6\}.
$$

**Proof.** An option reduces the middle heap, one end, or both the middle and one end. With $\oplus$ denoting binary XOR, we have

$$
c+b-a\ \le\ b+(a\oplus c)\ \le\ G(a,b,c)\ \le\ c+b+a.
\tag{1}
$$

At $b=0$ this is ordinary Nim. Increasing $b$ by one makes the former position and all its options accessible, so the value increases by at least one. The last bound follows by induction on the total. These bounds are a special case of [Beideman, Bowen and Müyesser, Corollary 2](https://math.colgate.edu/~integers/ug4/ug4.pdf).

Put $H_{a,b}(c)=G(a,b,c)-c$. Compute $G$ on $0\le a\le12$, $0\le b\le2$, $0\le c\le37$ by exactly the option rule above, recording the least missing value instead of just its zero test. These are the finite premises used in the proof, all verified in [check.py](check.py).

1. $G(12,2,2c)=2G(6,1,c)$ for $0\le c<7$. The seven values of $G(6,1,c)$ are $7,8,5,10,3,11,1$.
2. $H_{12,2}(c)=14$ for $14\le c\le37$.
3. $H_{a,b}(c+8)=H_{a,b}(c)$ for $0\le a\le6$, $0\le b\le1$, $15\le c\le26$.
4. The entries of $H_{6,1}$ at indices $7,\ldots,14$ and $15,\ldots,22$ are respectively
   $$(7,7,7,3,7,5,6,-5),\qquad(7,7,7,3,7,5,7,5).$$

For $c\ge38$, assume item 2 up to $c-1$. Reducing the right end to any of the previous 24 heights supplies every value from $c-10$ to $c+13$. By (1) the value must then be $c+14$. Hence item 2 persists forever.

For item 3 fix $c\ge27$. In finding $G(a,b,c)$ one need only test candidate values in the interval (1) from $c+b-a$ to $c+b+a$. A reduction to right height $j<c-12$ has value at most $j+b+a<c+b-a$ for $a\le6$. Discard these options both at column $c$ and, with the cutoff shifted by eight, at column $c+8$. The remaining options correspond by adding eight to the right height. Those reducing it use only columns $c-12,\ldots,c-1$. Those leaving it unchanged have smaller $a+b$. Induction first on $c$ and then on $a+b$ shows that all retained option values shift by eight. The candidate interval shifts by the same amount, proving item 3 for all $c\ge15$.

For $c\ge7$, item 2 forces $d=c+7$ when the double is P. The original position is N precisely where $H_{6,1}(c)\ne7$. Items 3–4 give exactly the indices stated, and item 1 excludes smaller indices. $\square$

## 3. Circular Nim

In $\mathrm{CN}(n,k)$ a move decreases a nonempty subset of the heaps in a cyclic window of $k$ consecutive sites. Empty heaps stay in place.

**Corollary.** For $k\ge2$ and $n\ge3k$, both (H) and its reverse fail for infinitely many positions in $\mathrm{CN}(n,k)$. For $k=2$ and $n\ge3$, (H) holds exactly when $n\le5$.

**Proof.** Number sites from zero. Use sites $0,1,k,2k$ for $a,b,c,d$ and put zero elsewhere. The only pairs sharing a window are $ab$ and $bc$, and no triple shares a window. Theorem 2 therefore applies, giving for example $(6,1,10,0,17,0)$ on the six-cycle. For each witness $x$, moving to a P-position $y$ also gives a move $2x\to2y$. Thus $2y$ is N. We can choose $y$ by lowering just the isolated heap to $G(6,1,c)$, so varying $c$ gives distinct examples in both directions. The argument relating the implications is Horrocks's.

On three and four sites the P-conditions are equality of all three heaps and equality of opposite pairs, respectively. On five sites [Ehrenborg and Steingrímsson, Proposition 8.3](https://www.ms.uky.edu/~jrge/papers/Simplicial_Nim.pdf#page=28) give, up to symmetry, $(M,m,u,v,m)$ with $M$ maximal and $M+m=u+v$. All these conditions are invariant under doubling. $\square$

**Proposition 3 (positive heaps).** The only $x\in\{1,\ldots,7\}^6$ violating (H) in $\mathrm{CN}(6,2)$ are the six rotations of
$$
(7,2,7,1,5,1).
$$
In particular, the smallest possible maximum heap of a positive witness is seven.

**Finite proof.** First, the direct recurrence in Section 1 on the box under $2x$ gives 1,915 P-positions among 111,375. It finds $2x$ and $(4,1,7,1,5,1)$ in the P-set. The second of these is reached from $x$ by playing the first two heaps.

For completeness, [the second algorithm](check.py) processes all $15^6=11{,}390{,}625$ positions with heights from 0 to 14. Index a position $u$ by $t=\sum_{i=0}^5 u_i15^i$. Process the indices in increasing order. At each unmarked index record a P-position, then mark every position in the box obtainable by increasing one or two entries of a cyclically adjacent pair. This marks precisely the positions with a move to that P-position, all later in the order. By induction the unmarked indices encountered are exactly the P-positions. There are 40,395. Whenever all six digits of such an index are positive and even, the index of its half is $t/2$ and has already been classified. The cases where this half was marked give precisely the rotations displayed above. $\square$

**Proposition 4 (two infinite slices).** Let $X=(1,2,1,u,1,v)$, $h=\min(u,v)$ and $d=u-v$, with $u,v\ge0$. Then

* $X$ is P exactly when $|d|=1$ and $h$ is odd.
* $2X$ is P exactly when $|d|=1$ and either $h=1$ or $h=20+12j$ for an integer $j\ge0$.

In particular, $(1,2,1,20+12j,1,21+12j)$ violates (H) for every $j\ge0$. Decreasing the last heap by two gives a positive P-position whose double is N.

On the slice through Proposition 3, $Y=(y,2,y,1,5,1)$ violates (H) exactly for $y=7,21,27$ or
$$
y\ge44,\qquad y\bmod96\in\{5,11,29,43,51,53,59,77,83,85,87,91\}.
$$

**Proof.** We use the [diagonal recurrence](../../review/games.md) for $(a,b,c,u,e,v)$, with upper bounds on $(a,b,c,e)$ of sum $S$. No heap in a P-position exceeds the sum of the others. Otherwise take such a P-position of least total and reduce the excessive heap by one. The resulting N-position has a move to P. If that move touches the same heap then the two moves combine into a legal move from the original P-position. If it does not, the new P-position still has an excessive heap, contradicting minimality.

Use one bit per edge to indicate whether a P-position can be obtained by weakly decreasing its two endpoints, allowing no change. Add a seventh bit for P itself. If $u>v+S$, no edge missing $u$ can have its bit set, and any P-position counted by another edge must lower $u$ to at most $v+S$. Hence replacing $u$ by $v+S+1$ leaves the label unchanged. The same holds with $u,v$ exchanged.

At each $h$ keep all labels for the bounded four heaps and $|d|\le S+1$. For each positive heap, decrement it by one and collect from the resulting label the two bits incident to that heap. Their union over all heaps detects precisely the edges giving a move to P. If empty, set all seven bits, otherwise keep just the union. Process bounded tuples in lexicographic order and then in increasing $|d|$. Decreasing a bounded heap or the larger variable uses an earlier entry on this diagonal. Decreasing a minimum variable uses the preceding diagonal, clipping $|d|$ at $S+1$. From $h=1$ on, this is the same deterministic update, so equal diagonals have equal futures.

The [finite check](positive.py) locates the following equalities. For $Y$, rotate by three sites first.

| Slice | Bounds including doubles | Labels per diagonal | Equal indices | Tested parameters |
|---|---|---:|---|---|
| $X$ | $(2,4,2,2)$ | 3,105 | 23, 47 | $0\le h<47$, $-5\le d\le5$ |
| $Y$ | $(2,10,2,4)$ | 19,305 | 122, 314 | $0\le y<314$ |

For each tested parameter the program checks the stated equivalences, using $(2h,2d)$ for the double and folding indices at the second equal diagonal back by the period. For $X$ the bound on excessive heaps excludes both P-conditions when $|d|>5$. Beyond the first equal index, increasing the parameter by the index gap (24 or 192) preserves both labels, since the doubled index increases by twice that gap. The displayed criteria have the same periods there. This proves the claims for all parameters. $\square$

This determines a scaling property of the cycle games. Classifying all their P-positions, including those of the four-heap subgame in [Kadam, Dufour and Heubach, Open Problem 3](https://arxiv.org/pdf/2604.02587v1#page=29), remains outside these results.

## Verification and scope

Run the following from the repository root with Python 3.12 and Lean 4.36.0.

~~~sh
python3.12 -B research-round-21/simplicial/check.py
python3.12 -B research-round-21/simplicial/positive.py
lean +leanprover/lean4:v4.36.0 research-round-15/lean/Problem01_DoublingConverse.lean
~~~

The Python program reproduces the table, verifies the 1,482-entry path calculation and checks an earlier six-vertex example with all initial heaps equal to one. It also checks Proposition 3 by the two algorithms above. Only the all-ones example is formalized in the [Lean proof](../../research-round-15/lean/Problem01_DoublingConverse.lean). Its theorem uses the unrestricted game and reports the axioms *propext* and *Quot.sound*. The smaller examples, the inductions and the classifications are separate arguments.

AI assistance was used in finding examples, deriving proofs, writing code, checking sources and drafting this note. No human peer review or claim of priority is implied. The [source review and verification record](README.md) distinguish the direct consequence of the triangle formula from the additional claims.
