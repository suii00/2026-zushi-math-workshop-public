For a set $S\subseteq\mathbb{N}$ and $n\ge1$, a **sum-permutation** for $S$ on $[n]=\{1,\ldots,n\}$ is a permutation $\pi$ such that $i+\pi(i)\in S$ for every $i\in[n]$. The formalization represents $i\in[n]$ by a zero-based finite index and evaluates the corresponding sum as $(i+1)+(\pi(i)+1)$.

A **canonical sequence** $(a_i)_{i\ge0}$ satisfies $a_0=2$ and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge0).$$
A **canonical set** is $S=\{a_i:i\ge0\}\cup T$ for such a sequence and some $T\subseteq\{1\}$. This zero-based convention is the paper's one-based convention shifted by one.

If $S\subseteq\mathbb{Z}_{>0}$ has exactly one sum-permutation on $[n]$ for every $n\ge1$, then $S$ is canonical.

This completes the necessity direction from unique sum-permutability to the explicit canonical-set description.

## Proof idea

First derive unique membership in every dyadic interval from unique sum-permutability. Then apply the interval-to-canonical theorem, using the same positivity hypothesis.

## Reduction structure

The uploaded proof uses the following platform lemmas, each already verified before its parent is submitted:

- `SumPerm.uniqueInDyadic_imp_canonicalSet` — The dyadic interval condition implies canonicity
- `SumPerm.uniqueSumPerm_imp_uniqueInDyadic` — Unique sum-permutability implies dyadic uniqueness

These imported statements supply exactly the reduction steps described above; the proof does not import its own target.
