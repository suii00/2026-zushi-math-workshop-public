For a set $S\subseteq\mathbb{N}$ and $n\ge1$, a **sum-permutation** for $S$ on $[n]=\{1,\ldots,n\}$ is a permutation $\pi$ such that $i+\pi(i)\in S$ for every $i\in[n]$. The formalization represents $i\in[n]$ by a zero-based finite index and evaluates the corresponding sum as $(i+1)+(\pi(i)+1)$.

A **canonical sequence** $(a_i)_{i\ge0}$ satisfies $a_0=2$ and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge0).$$
A **canonical set** is $S=\{a_i:i\ge0\}\cup T$ for such a sequence and some $T\subseteq\{1\}$. This zero-based convention is the paper's one-based convention shifted by one.

Let $S$ be canonical, let $n\ge1$, and choose $a\in S$ with $n<a\le2n$. Let $\pi$ be a sum-permutation for $S$ on $[n]$, and let $\pi'$ be a sum-permutation for $S$ on $[a-n-1]$. Then
$$\pi(i)=a-i\quad(a-n\le i\le n),$$
and $\pi$ agrees with $\pi'$ on $[1,a-n-1]$. The second clause is vacuous when the lower interval is empty.

This is the explicit reflection recursion stated in the paper.

## Proof idea

Paste $\pi'$ on the lower block to the upper reflection. Canonicity gives uniqueness at size $n$, so the given $\pi$ equals this pasted map. The two blockwise evaluations are then immediate.

## Reduction structure

The uploaded proof uses the following platform lemmas, each already verified before its parent is submitted:

- `SumPerm.canonicalSet_imp_uniqueSumPerm` — Canonical sets admit a unique sum-permutation at every size

These imported statements supply exactly the reduction steps described above; the proof does not import its own target.
