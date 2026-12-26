For a set $S\subseteq\mathbb{N}$ and $n\ge1$, a **sum-permutation** for $S$ on $[n]=\{1,\ldots,n\}$ is a permutation $\pi$ such that $i+\pi(i)\in S$ for every $i\in[n]$. The formalization represents $i\in[n]$ by a zero-based finite index and evaluates the corresponding sum as $(i+1)+(\pi(i)+1)$.

A **canonical sequence** $(a_i)_{i\ge0}$ satisfies $a_0=2$ and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge0).$$
A **canonical set** is $S=\{a_i:i\ge0\}\cup T$ for such a sequence and some $T\subseteq\{1\}$. This zero-based convention is the paper's one-based convention shifted by one.

If $S$ is canonical, then for every $n\ge1$ there is exactly one sum-permutation for $S$ on $[n]$.

This is the sufficiency direction from the canonical-set condition to unique sum-permutability.

## Proof idea

For each $n$, select the unique canonical-sequence term in $(n,2n]$ and form its finite prefix. The range representation identifies this prefix with $S\cap[2,2n]$. The Reflection Lemma then supplies exactly one sum-permutation at that size.

## Reduction structure

The uploaded proof uses the following platform lemmas, each already verified before its parent is submitted:

- `SumPerm.canonicalSeq_unique_in_dyadic` — The unique dyadic element of a canonical sequence
- `SumPerm.isCanonicalSet_iff_sdiff` — Canonical sets by removing the optional element one
- `SumPerm.reflection_unique` — The Reflection Lemma: existence and uniqueness

These imported statements supply exactly the reduction steps described above; the proof does not import its own target.
