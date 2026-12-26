For a set $S\subseteq\mathbb{N}$ and $n\ge1$, a **sum-permutation** for $S$ on $[n]=\{1,\ldots,n\}$ is a permutation $\pi$ such that $i+\pi(i)\in S$ for every $i\in[n]$. The formalization represents $i\in[n]$ by a zero-based finite index and evaluates the corresponding sum as $(i+1)+(\pi(i)+1)$.

For
$$S=\{2^k+1:k\ge0\}=\{2,3,5,9,17,\ldots\},$$
there is exactly one sum-permutation for $S$ on $[n]$ for every $n\ge1$.

This is the second extremal canonical family in the paper.

## Proof idea

The sequence $a_i=2^i+1$ satisfies $a_0=2$ and $a_{i+1}=2a_i-1$. Its range is exactly $\{2^k+1:k\ge0\}$, so the set is canonical and the general sufficiency theorem applies.

## Reduction structure

The uploaded proof uses the following platform lemmas, each already verified before its parent is submitted:

- `SumPerm.canonicalSet_imp_uniqueSumPerm` — Canonical sets admit a unique sum-permutation at every size

These imported statements supply exactly the reduction steps described above; the proof does not import its own target.
