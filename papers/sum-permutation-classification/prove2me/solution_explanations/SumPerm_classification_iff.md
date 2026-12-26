For a set $S\subseteq\mathbb{N}$ and $n\ge1$, a **sum-permutation** for $S$ on $[n]=\{1,\ldots,n\}$ is a permutation $\pi$ such that $i+\pi(i)\in S$ for every $i\in[n]$. The formalization represents $i\in[n]$ by a zero-based finite index and evaluates the corresponding sum as $(i+1)+(\pi(i)+1)$.

A **canonical sequence** $(a_i)_{i\ge0}$ satisfies $a_0=2$ and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge0).$$
A **canonical set** is $S=\{a_i:i\ge0\}\cup T$ for such a sequence and some $T\subseteq\{1\}$. This zero-based convention is the paper's one-based convention shifted by one.

Let $S\subseteq\mathbb{Z}_{>0}$. The following three conditions are equivalent:

1. For every $n\ge1$, there is exactly one sum-permutation for $S$ on $[n]$.
2. For every $n\ge1$, there is exactly one $a\in S$ with $n<a\le2n$.
3. $S$ is canonical.

The formal result returns the conjunction of (i)$\leftrightarrow$(ii) and (ii)$\leftrightarrow$(iii). Its positivity hypothesis encodes $S\subseteq\mathbb{Z}_{>0}$.

## Proof idea

Combine the four implication lemmas: unique sum-permutability gives dyadic uniqueness, dyadic uniqueness gives canonicity, canonicity gives unique sum-permutability, and canonicity also gives dyadic uniqueness directly. These implications yield the two equivalences in the conclusion.

## Reduction structure

The uploaded proof uses the following platform lemmas, each already verified before its parent is submitted:

- `SumPerm.canonicalSet_imp_uniqueInDyadic` — Canonical sets satisfy the dyadic uniqueness condition
- `SumPerm.canonicalSet_imp_uniqueSumPerm` — Canonical sets admit a unique sum-permutation at every size
- `SumPerm.uniqueInDyadic_imp_canonicalSet` — The dyadic interval condition implies canonicity
- `SumPerm.uniqueSumPerm_imp_uniqueInDyadic` — Unique sum-permutability implies dyadic uniqueness

These imported statements supply exactly the reduction steps described above; the proof does not import its own target.
