Let $S\subseteq\mathbb{Z}_{>0}$. For an integer $n\geq 1$, a permutation $\pi$ of $[n]=\{1,\ldots,n\}$ is a **sum-permutation** for $S$ when $i+\pi(i)\in S$ for every $i\in[n]$. The following three conditions are equivalent:

1. For every $n\geq 1$, there is exactly one sum-permutation for $S$ on $[n]$.
2. For every $n\geq 1$, the intersection $S\cap(n,2n]$ has exactly one element.
3. There are a sequence $(a_i)_{i\geq1}$ and a set $T\subseteq\{1\}$ such that $S=\{a_i:i\geq1\}\cup T$, $a_1=2$, and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\geq1).$$

The formal statement returns the conjunction of (i)$\leftrightarrow$(ii) and (ii)$\leftrightarrow$(iii), using `Set.ncard` for the finite cardinality in (ii). Its positivity hypothesis `hpos` encodes $S\subseteq\mathbb{Z}_{>0}$. The paper's sequence index $i\geq1$ corresponds to Lean's zero-based index, with `a 0 = 2`. This is the headline classification theorem for the sum-permutation project.

## Proof idea

Rewrite the dyadic uniqueness predicate using its equivalent `Set.ncard` formulation. The goal is then exactly the classification theorem in existence–uniqueness form.

## Reduction structure

The uploaded proof uses the following platform lemmas, each already verified before its parent is submitted:

- `SumPerm.classification_iff` — Classification of sum-target sets
- `SumPerm.hasUniqueInDyadic_iff_ncard` — Unique dyadic membership in interval and cardinality form

These imported statements supply exactly the reduction steps described above; the proof does not import its own target.
