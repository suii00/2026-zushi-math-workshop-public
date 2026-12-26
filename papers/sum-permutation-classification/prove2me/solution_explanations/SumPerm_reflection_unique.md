For a set $S\subseteq\mathbb{N}$ and $n\ge1$, a **sum-permutation** for $S$ on $[n]=\{1,\ldots,n\}$ is a permutation $\pi$ such that $i+\pi(i)\in S$ for every $i\in[n]$. The formalization represents $i\in[n]$ by a zero-based finite index and evaluates the corresponding sum as $(i+1)+(\pi(i)+1)$.

A **canonical sequence** $(a_i)_{i\ge0}$ satisfies $a_0=2$ and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge0).$$
A **canonical set** is $S=\{a_i:i\ge0\}\cup T$ for such a sequence and some $T\subseteq\{1\}$. This zero-based convention is the paper's one-based convention shifted by one.

A **canonical prefix with maximum $m$** is a finite set $P=\{a_0,\ldots,a_k\}$ obtained from a canonical sequence with $a_k=m$.

Let $n\ge1$, let $P$ be a canonical prefix with maximum $a$, where $n<a\le2n$, and suppose $S\cap[2,2n]=P$. Then there is exactly one sum-permutation for $S$ on $[n]$.

The statement applies uniformly for $n\ge1$, including the one-element base case. It is the existence–uniqueness component of the Reflection Lemma.

## Proof idea

Use strong induction on $n$. For existence, paste a solution on the lower block to the reflection on the upper block; the lower instance is obtained by prefix truncation and the induction hypothesis. For uniqueness, the forcing theorem fixes the upper block, while restriction to the lower block and the induction hypothesis determine the remainder.

## Reduction structure

The uploaded proof uses the following platform lemmas, each already verified before its parent is submitted:

- `SumPerm.canonicalPrefix_inter_le` — Canonical-prefix truncation
- `SumPerm.reflection_forced_on_upper` — Forced reflection on the upper block

These imported statements supply exactly the reduction steps described above; the proof does not import its own target.
