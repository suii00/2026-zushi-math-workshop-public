# The second-order term for the maximum size of a graph with a good edge labelling

Research draft, 25 December 2026 · Workshop problem 14, extremal variant

**Abstract.** Let $f(n)$ be the maximum number of edges in a simple graph on $n$ vertices that admits an edge labelling with at most one nondecreasing path for each ordered pair of vertices. Write $K=\lfloor\log_2 n\rfloor$ and $U(n)=n(K-1+n/2^K)/2$. We prove
$$
0\le U(n)-f(n)\le 3\sqrt n.
$$
This determines the term of order $n$ in the difference between $f(n)$ and $n\log_2 n/2$. Whenever $2U(n)$ is integral, $f(n)=\lfloor U(n)\rfloor$. When $U(n)$ is integral, the same construction maximizes the lengths of complete gossip schemes without duplicate transmissions and of solutions to the addition game.

## 1. The question

[Araújo, Cohen, Giroire and Havet, Problem 37, p. 2512](https://www-sop.inria.fr/members/Frederic.Giroire/publis/2012-DAM-good-edge-labeling.pdf#page=11) ask for $f(n)$. Their Problem 34 about planar graphs of girth at least five remains outside the scope of this paper. All graphs here are finite and simple. A *good* labelling assigns real numbers to edges so that between each ordered pair there is at most one simple path with nondecreasing labels.

Let $b(n)$ count all ones in the binary expansions of $0,\ldots,n-1$. [Mehrabian, Mitsche and Prałat (MMP), Theorem 1](https://arxiv.org/pdf/1211.2641#page=2) proved $b(n)\le f(n)\le n\log_2 n/2$ with a gap of order at most $n$. They asked about the second-order term and whether $f(n)=b(n)$ [in §3, pp. 9–10](https://arxiv.org/pdf/1211.2641#page=9). The latter question has a negative answer. [Klein, Corollary 6.1 and Example 6.2](https://arxiv.org/pdf/2612.04841#page=13) obtains $16=f(10)>b(10)=15$ from a Boolean Bruhat interval.

The upper bound $U$ already occurs for even $n$ in [MMP's proof, p. 5](https://arxiv.org/pdf/1211.2641#page=5). Their [Corollary 2](https://arxiv.org/pdf/1211.2641#page=3) gives $2f(n)+n\le f(2n)$, so $U(2n)=2U(n)+n$ gives it for odd $n$ too. Our contribution concerns how closely one can attain this bound.

**Theorem 1.** For $n\ge1$, write $n=m\ell$ with $m$ odd and $\ell$ a power of two.

1. If $m\le\ell$, then $f(n)=U(n)$, and every ordered pair is connected by an increasing path in the construction.
2. If $\ell<m<2\ell$, then $f(n)=U(n)-1/2$.
3. For all $n$, $0\le U(n)-f(n)\le3\sqrt n$.

The first two ranges are precisely the integer and nonintegral half-integer cases of $U(n)$, respectively. For $n=1$ this is immediate. For odd $n>1$, the numerator of $U(n)$ over $2^{K+1}$ is odd and $K\ge1$. For even $n$ and $\ell=2^s$, the summand $n(K-1)/2$ is integral and the exponent of two in $n^2/2^{K+1}$ is $s-1-\lfloor\log_2 m\rfloor$, proving the assertion.

## 2. Calls and an upper bound

Each participant starts with one distinct item. In a call, both participants replace their sets of items by the union. Require the two sets to be disjoint before every call. A scheme is *complete* if everyone ends up with all items.

In a good labelling, break ties arbitrarily. Every increasing path in the resulting order was nondecreasing before. Every increasing walk is simple, since a shortest closed segment would provide two different increasing paths from its first vertex to its penultimate vertex, one using just the last edge. Reading edges in order as calls, the number of increasing walks from a fixed source to each participant starts as an indicator vector and updates both endpoints to the sum of their entries. This counts the empty walk. Thus goodness implies disjointness at every call. Conversely, disjointness keeps all entries at most one. It also precludes repeated calls between the same two participants. The chronological order therefore gives a good labelling.

[West (1982), pp. 418–419](https://dwest.web.illinois.edu/pubs/nodup.pdf) studies complete schemes. Following [Miklós, Newman, Seress and West (1988), pp. 266–267](https://www.dwest.web.illinois.edu/pubs/addgame.pdf#page=2), write $k(n)$ for their maximum length, and $h(n)$ for the maximum length of a solution of the addition game. In the latter game, $n$ numbers start at one, a move replaces two values $a,b$ by $a+b,a+b$, and all final values must be $n$. Both maxima are used only when feasible. Their Theorem 1 bounds $h(n)$ by $n\log_2 n/2$.

Here is a short common upper bound. Let $v$ linearly interpolate $v(2^j)=j$ for $j\ge0$. It is increasing and concave, and $v(2x)=v(x)+1$ for $x\ge1$. Hence
$$
2v(a+b)-v(a)-v(b)\ge 2.
$$
The sum of $v$ over the participants' set sizes or game values starts at zero and ends at most at $nv(n)=2U(n)$. This proves the bound in all three settings. In particular, a complete scheme of length $U(n)$ proves $k(n)=h(n)=f(n)=U(n)$, since the sizes in a complete scheme solve the addition game.

## 3. Complete schemes at integral values

Let $\ell=2^s\ge m$. Form $m$ groups of $\ell$ participants. Within each group use the $s$ matchings of an $s$-cube in coordinate order. At each step two disjoint subcubes exchange their information in pairs. This takes $ns/2$ calls and leaves each participant knowing exactly the items of that group.

Put $j=\lfloor\log_2 m\rfloor$. Take a complete binary tree of depth $j$ and split $m-2^j$ leaves into two children each. Label the $m$ leaves bijectively by the group indices modulo $m$. Make $m$ copies, adding a different cyclic shift to the labels in each copy.

A leaf at depth $d$ requires $\ell 2^{-d}$ participants from its group. This is integral since $d\le\lceil\log_2 m\rceil\le s$. Each group occurs once at every leaf position across the copies. The leaf weights $2^{-d}$ sum to one, as splitting preserves the sum. Thus each participant can be assigned to exactly one leaf of one copy.

Work upwards in each copy. At an internal node the two children provide equal numbers of participants. Pair them across the two children and make one call per pair. Each participant now knows all items below the node, since the two sets of group labels are disjoint. At the root everyone has all $n$ items.

The sum of $2^{-d}$ over internal nodes is $j+(m-2^j)/2^j$, counting the first $j$ levels and the extra splits. Each such node contributes $\ell 2^{-d}/2$ calls. Hence the total in both phases is
$$
\frac n2\left(s+j+\frac{m-2^j}{2^j}\right)=U(n).
$$
This proves part 1 and the assertion about $k(n)$ and $h(n)$. For example, all three maxima are 105 at $n=40$ and 161 at $n=56$.

## 4. Losing half a call

Suppose $\ell<m<2\ell$ and put $r=m-\ell$. Both $m$ and $r$ are odd, with $2r\le m-1$. Begin with the same group calls. We will form $m$ teams of $\ell$ participants each, with disjoint sets of known items within each team.

Number the groups around a circle and let $e_i$ join group $i$ to group $i+1$, with indices reduced modulo $m$. For team $j$ request the matching
$$
e_j,e_{j+2},\ldots,e_{j+2r-2}.
$$
If the last edge has an odd index in $\{0,\ldots,m-1\}$, advance that edge by one. The result is still a matching since its vertices lie within the $2r+1\le m$ consecutive positions starting at $j$. A team requests one participant knowing both groups of each edge and one from each unmatched group. This gives $r+(m-2r)=\ell$ places.

Before the adjustment each edge occurs $r$ times and comes last once. Afterwards the multiplicities are $r$ for $e_0$, $r-1$ for odd indices and $r+1$ for positive even indices. Pair the requests for each edge. One call between participants of its two groups supplies two distinct teams, one participant to each. For the sole unpaired request for $e_0$, send one participant from group zero without a call.

Group zero occurs as an endpoint $2r+1$ times, group one $2r-1$ times and all others $2r$ times. Including unmatched places, the respective numbers of participants used are
$$
m-(2r+1)+r+1,\qquad m-(2r-1)+(r-1),\qquad m-2r+r.
$$
All equal $\ell$. Each team can now run its own $s$-cube scheme. Only one team lacks the items of group one. The total number of calls is $ns+(mr-1)/2=U(n)-1/2$, proving part 2 by integrality of the edge count.

## 5. Rounding at the nearest multiple

The following matching argument and the restricted cube are from [MMP, Lemma 1, Corollary 2 and §2.2](https://arxiv.org/pdf/1211.2641#page=3). Joining two disjoint good graphs by a matching preserves goodness. Put matching edges last. An increasing path that crosses ends immediately after crossing, so its last edge is determined by its endpoint and the part before crossing is unique. Thus
$$
f(a+b)\ge f(a)+f(b)+\min(a,b).
$$

We give an elementary starting estimate for induction. The cube on binary strings restricted to integers below $n$ has $b(n)$ edges, counting each edge at the larger endpoint. Ordering by coordinate gives a good labelling since a coordinate can change at most once. Set $C(n)=U(n)-b(n)$. At powers of two $C(n)=0$. For $n=Q+y$ with $Q=2^K$ and $0<y<Q$, put $t=y/Q$ and $j=K-\lfloor\log_2 y\rfloor$. From $b(Q+y)=KQ/2+y+b(y)$,
$$
C(n)-C(y)=\frac Q2\bigl(jt-(2^j-1)t^2\bigr)
  \le\frac{Qj^2}{8(2^j-1)}\le\frac Q4.
$$
Indeed $j^2\le2(2^j-1)$ for $j\ge1$, by induction using $2j+1\le 2^{j+1}$. Therefore $C(n)\le n/4$. This suffices for $n<128$.

For $n\ge128$, let $x=n/2$ and take the least power of two $w\ge\sqrt{x}$. Choose a nearest multiple $a$ of $w$ to $x$ and put $b=n-a$, $\delta=|x-a|$. Then
$$
\delta\le w/2<\sqrt{x}\le x/8,\qquad b\le9n/16.
$$
Since $w^2$ is a multiple of $w$ at least $x$, we have $0<a\le w^2$. Its odd part is at most $a/w\le w$ and its power of two factor is at least $w$. Part 1 gives $f(a)=U(a)$.

Extend $U$ to real arguments at least one by the same formula. It is continuous and convex on each closed interval between consecutive powers of two. Every power of two in $[x-\delta,x+\delta]$ is at least $w$, hence a multiple of $w$. By the nearest choice of $a$, none lies in the open interval. Thus
$$
U(a)+U(b)\ge2U(x)=U(n)-x.
$$
For $D(n)=U(n)-f(n)$, the matching construction and $\min(a,b)=x-\delta$ give
$$
D(n)\le D(b)+\delta\le 3\sqrt b+\sqrt x
\le (9/4+1/\sqrt2)\sqrt n<3\sqrt n.
$$
This completes the induction.

## 6. The oscillating term

Writing $t_n=n/2^{\lfloor\log_2 n\rfloor}$, Theorem 1 gives
$$
\frac{(n/2)\log_2 n-f(n)}n
=\frac{\log_2 t_n-t_n+1}{2}+O(n^{-1/2}).
$$
The right-hand main term vanishes at the endpoints of $[1,2]$ and is largest at $1/\ln 2$. The limit inferior is zero along powers of two. The limit superior is $(\log_2(1/\ln 2)-1/\ln 2+1)/2$, attained in the limit along $\lfloor2^j/\ln 2\rfloor$. The optimal uniform order of $D(n)$ remains open here.

## Verification and provenance

The proof uses no computation. Run `python3.12 -B research-round-21/labeling/verify_gossip.py` from the repository root for [finite checks](verify_gossip.py) with [expected output](verify_gossip.log). They check the arithmetic through 65,536 and replay 520 schedules in both time orders. The schedules test disjointness and count calls. They do not certify optimality independently of the proof.

This AI-assisted workshop draft builds on the [complete schedules](../../research-round-16/graphs/balanced-gossip.md) and [half-integral construction](../../research-round-16/graphs/half-integral-gossip.md). The nearest-multiple argument sharpens the earlier constant 12. The older [Lean verification](../../research-round-16/graphs/dyadic-lean.md) covers the graph upper bound via a different argument. The constructions, the error bound and the joint conclusion for complete schemes and the addition game have no formal verification here. Priority and independent human review remain unconfirmed.
