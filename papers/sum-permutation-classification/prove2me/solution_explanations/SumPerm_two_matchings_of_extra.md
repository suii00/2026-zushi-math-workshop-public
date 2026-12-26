For a set $S\subseteq\mathbb{N}$ and $n\ge1$, a **sum-permutation** for $S$ on $[n]=\{1,\ldots,n\}$ is a permutation $\pi$ such that $i+\pi(i)\in S$ for every $i\in[n]$. The formalization represents $i\in[n]$ by a zero-based finite index and evaluates the corresponding sum as $(i+1)+(\pi(i)+1)$.

A **canonical sequence** $(a_i)_{i\ge0}$ satisfies $a_0=2$ and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge0).$$
A **canonical set** is $S=\{a_i:i\ge0\}\cup T$ for such a sequence and some $T\subseteq\{1\}$. This zero-based convention is the paper's one-based convention shifted by one.

A **canonical prefix with maximum $m$** is a finite set $P=\{a_0,\ldots,a_k\}$ obtained from a canonical sequence with $a_k=m$.

Let $n\ge2$, and let $P$ be a canonical prefix with maximum $a\in(n,2n]$. If $E\subseteq\{2n-1,2n\}$ is nonempty and disjoint from $P$, then $P\cup E$ admits at least two distinct sum-permutations on $[n]$:
$$\exists\pi_1\ne\pi_2\quad\text{such that both are sum-permutations for }P\cup E.$$

This obstruction is the key to the necessity direction of the classification.

## Proof idea

Start with the canonical solution $\pi_1$. If $2n\in E$, extend a solution at size $n-1$ by fixing the last point. Otherwise $2n-1\in E$, and one extends a solution at size $n-2$ by exchanging the last two points (with $n=2$ handled directly). The final value of $\pi_2$ differs from that of $\pi_1$, since the disjointness hypothesis excludes equality of the relevant sums.

## Reduction structure

The uploaded proof uses the following platform lemmas, each already verified before its parent is submitted:

- `SumPerm.canonicalPrefix_inter_le` — Canonical-prefix truncation
- `SumPerm.reflection_forced_on_upper` — Forced reflection on the upper block
- `SumPerm.reflection_unique` — The Reflection Lemma: existence and uniqueness

These imported statements supply exactly the reduction steps described above; the proof does not import its own target.
