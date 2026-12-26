For a set $S\subseteq\mathbb{N}$ and $n\ge1$, a **sum-permutation** for $S$ on $[n]=\{1,\ldots,n\}$ is a permutation $\pi$ such that $i+\pi(i)\in S$ for every $i\in[n]$. The formalization represents $i\in[n]$ by a zero-based finite index and evaluates the corresponding sum as $(i+1)+(\pi(i)+1)$.

Suppose $S$ has exactly one sum-permutation on $[n]$, and let $\pi$ be that permutation. Then
$$\pi^{-1}=\pi.$$

The conclusion is valid for every $n$, including the empty permutation on $[0]$ when the uniqueness hypothesis is supplied.

## Proof idea

The defining sum condition is symmetric, so $\pi^{-1}$ is a sum-permutation whenever $\pi$ is. Both $\pi$ and $\pi^{-1}$ must therefore equal the unique witness, and transitivity gives $\pi^{-1}=\pi$.

## Formalization note

This is a direct proof. Its custom definitions come from the uploaded `Definitions` bundles, and it has no theorem-node prerequisites.
