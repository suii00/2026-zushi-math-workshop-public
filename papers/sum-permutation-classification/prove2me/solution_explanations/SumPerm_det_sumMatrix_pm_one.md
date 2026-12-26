Write $A_n(S)$ for the $n\times n$ integer matrix whose $(i,j)$-entry is $1$ when $i+j\in S$ and $0$ otherwise, using $1\le i,j\le n$.

A **canonical sequence** $(a_i)_{i\ge0}$ satisfies $a_0=2$ and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge0).$$
A **canonical set** is $S=\{a_i:i\ge0\}\cup T$ for such a sequence and some $T\subseteq\{1\}$. This zero-based convention is the paper's one-based convention shifted by one.

If $S$ is canonical and $n\ge1$, then
$$\det A_n(S)\in\{1,-1\}.$$

This is the determinant-magnitude consequence of the unique sum-permutation and involution properties.

## Proof idea

Canonicity supplies a unique sum-permutation, and the determinant therefore equals its sign. The sign of a permutation is a unit in $\{\pm1\}$, giving the required disjunction.

## Reduction structure

The uploaded proof uses the following platform lemmas, each already verified before its parent is submitted:

- `SumPerm.canonicalSet_imp_uniqueSumPerm` — Canonical sets admit a unique sum-permutation at every size
- `SumPerm.det_sumMatrix_eq_sign` — The determinant of the sum-indicator matrix equals the permutation sign

These imported statements supply exactly the reduction steps described above; the proof does not import its own target.
