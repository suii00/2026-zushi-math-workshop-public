A **canonical sequence** $(a_i)_{i\ge0}$ satisfies $a_0=2$ and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge0).$$
A **canonical set** is $S=\{a_i:i\ge0\}\cup T$ for such a sequence and some $T\subseteq\{1\}$. This zero-based convention is the paper's one-based convention shifted by one.

If $S$ is canonical, then for every $n\ge1$ there is exactly one $a\in S$ such that
$$n<a\le2n.$$

This proves the implication from the canonical-set condition to the interval condition in the classification theorem.

## Proof idea

Write $S\setminus\{1\}$ as the range of a canonical sequence and apply the sequence-level dyadic uniqueness theorem. Since $1$ cannot lie in $(n,2n]$ for $n\ge1$, restoring the optional subset of $\{1\}$ does not change either existence or uniqueness.

## Reduction structure

The uploaded proof uses the following platform lemmas, each already verified before its parent is submitted:

- `SumPerm.canonicalSeq_unique_in_dyadic` — The unique dyadic element of a canonical sequence
- `SumPerm.isCanonicalSet_iff_sdiff` — Canonical sets by removing the optional element one

These imported statements supply exactly the reduction steps described above; the proof does not import its own target.
