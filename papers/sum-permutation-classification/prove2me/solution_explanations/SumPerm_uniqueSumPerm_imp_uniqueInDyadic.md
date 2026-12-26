For a set $S\subseteq\mathbb{N}$ and $n\ge1$, a **sum-permutation** for $S$ on $[n]=\{1,\ldots,n\}$ is a permutation $\pi$ such that $i+\pi(i)\in S$ for every $i\in[n]$. The formalization represents $i\in[n]$ by a zero-based finite index and evaluates the corresponding sum as $(i+1)+(\pi(i)+1)$.

If $S$ has exactly one sum-permutation on $[n]$ for every $n\ge1$, then for every $n\ge1$ there is exactly one $a\in S$ satisfying
$$n<a\le2n.$$

This is the necessity implication from condition (i) to condition (ii) of the classification.

## Proof idea

Represent $S\cap[2,2n]$ as a canonical prefix with maximum $a\in(n,2n]$. The maximum belongs to the dyadic interval. Any earlier prefix value is at most $n$, because its successor is at least twice its value minus one and the prefix ends at $a\le2n$; this proves uniqueness.

## Reduction structure

The uploaded proof uses the following platform lemmas, each already verified before its parent is submitted:

- `SumPerm.uniqueSumPerm_prefix` — Unique sum-permutability forces every finite prefix to be canonical

These imported statements supply exactly the reduction steps described above; the proof does not import its own target.
