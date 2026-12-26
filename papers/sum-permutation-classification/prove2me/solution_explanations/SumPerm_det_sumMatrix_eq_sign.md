For a set $S\subseteq\mathbb{N}$ and $n\ge1$, a **sum-permutation** for $S$ on $[n]=\{1,\ldots,n\}$ is a permutation $\pi$ such that $i+\pi(i)\in S$ for every $i\in[n]$. The formalization represents $i\in[n]$ by a zero-based finite index and evaluates the corresponding sum as $(i+1)+(\pi(i)+1)$.

Write $A_n(S)$ for the $n\times n$ integer matrix whose $(i,j)$-entry is $1$ when $i+j\in S$ and $0$ otherwise, using $1\le i,j\le n$.

Let $\pi$ be a sum-permutation for $S$ on $[n]$, and suppose it is the only such permutation. Then
$$\det A_n(S)=\operatorname{sgn}(\pi).$$

The uniqueness hypothesis makes precisely one permutation contribute to the determinant expansion.

## Proof idea

Expand the determinant over all permutations. The product associated with $\sigma$ is nonzero exactly when $\sigma$ is a sum-permutation. Uniqueness therefore eliminates every term except the one indexed by $\pi$, whose product is $1$ and whose coefficient is $\operatorname{sgn}(\pi)$.

## Formalization note

This is a direct proof. Its custom definitions come from the uploaded `Definitions` bundles, and it has no theorem-node prerequisites.
