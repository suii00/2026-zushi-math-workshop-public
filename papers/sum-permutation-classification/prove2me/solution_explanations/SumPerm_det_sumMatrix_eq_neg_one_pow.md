For a set $S\subseteq\mathbb{N}$ and $n\ge1$, a **sum-permutation** for $S$ on $[n]=\{1,\ldots,n\}$ is a permutation $\pi$ such that $i+\pi(i)\in S$ for every $i\in[n]$. The formalization represents $i\in[n]$ by a zero-based finite index and evaluates the corresponding sum as $(i+1)+(\pi(i)+1)$.

Write $A_n(S)$ for the $n\times n$ integer matrix whose $(i,j)$-entry is $1$ when $i+j\in S$ and $0$ otherwise, using $1\le i,j\le n$.

Let $\pi$ be the unique sum-permutation for $S$ on $[n]$, and let $F(n)$ be its number of fixed points. Then $n-F(n)$ is even and
$$\det A_n(S)=(-1)^{(n-F(n))/2}.$$

The subtraction and division are taken in the natural numbers; the asserted evenness makes the exponent exact.

## Proof idea

The unique permutation is an involution. Its moved-point count is the complement of its fixed-point count, namely $n-F(n)$. Combine the determinant-as-sign identity with the involution-sign formula to obtain evenness and the displayed power of $-1$.

## Reduction structure

The uploaded proof uses the following platform lemmas, each already verified before its parent is submitted:

- `SumPerm.det_sumMatrix_eq_sign` — The determinant of the sum-indicator matrix equals the permutation sign
- `SumPerm.involution_sign_eq_neg_one_pow` — The sign of an involution from its moved-point count
- `SumPerm.uniqueSumPerm_involution` — A unique sum-permutation is an involution

These imported statements supply exactly the reduction steps described above; the proof does not import its own target.
