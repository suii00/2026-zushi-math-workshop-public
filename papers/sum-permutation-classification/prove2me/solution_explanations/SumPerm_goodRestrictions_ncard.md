For a set $S\subseteq\mathbb{N}$ and $n\ge1$, a **sum-permutation** for $S$ on $[n]=\{1,\ldots,n\}$ is a permutation $\pi$ such that $i+\pi(i)\in S$ for every $i\in[n]$. The formalization represents $i\in[n]$ by a zero-based finite index and evaluates the corresponding sum as $(i+1)+(\pi(i)+1)$.

Let $\mathcal G_N$ be the set of restrictions $S\cap[2,2N]$ where $S\subseteq\mathbb{Z}_{>0}$ has exactly one sum-permutation on $[n]$ for every $n\ge1$. For every $N\ge1$,
$$|\mathcal G_N|=N.$$

This is the exact finite count for restrictions of sets satisfying the paper's main uniqueness condition.

## Proof idea

Transport cardinality along the bijection for admissible restrictions. Its domain is the integer interval $(N,2N]$, whose cardinality is $N$.

## Reduction structure

The uploaded proof uses the following platform lemmas, each already verified before its parent is submitted:

- `SumPerm.goodRestrictions_bijOn` — Admissible restrictions biject with a dyadic interval

These imported statements supply exactly the reduction steps described above; the proof does not import its own target.
