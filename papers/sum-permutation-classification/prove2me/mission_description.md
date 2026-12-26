## Motivation

A permutation can encode a perfect matching in a bipartite graph, and a permanent counts those matchings. When only the identity-like term survives, that combinatorial uniqueness also determines a determinant sign. Zhi-Wei Sun studied this setting for target sets of integers and proved both an existence theorem for involutions and uniqueness for powers of two ([arXiv:1811.10503](https://arxiv.org/abs/1811.10503), [DOI](https://doi.org/10.1007/s10801-021-01028-8)). The present mission concerns the full classification behind those examples: which target sets enforce exactly one matching at every finite size?

The answer is useful independently of the original examples. It characterizes the admissible sets by a simple interval condition and by an explicit recursive family, making their finite restrictions and associated determinant formulas accessible to computation and formal reuse.

## Setting

Let $S\subseteq\mathbb Z_{>0}$ and let $[n]=\{1,\ldots,n\}$. A **sum-permutation** for $S$ on $[n]$ is a permutation $\pi$ of $[n]$ such that

$$
i+\pi(i)\in S\qquad\text{for every }i\in[n].
$$

Equivalently, $\pi$ is a perfect matching in the bipartite graph on $[n]\sqcup[n]$ with an edge $(i,j)$ precisely when $i+j\in S$.

Three notions organize the classification. First, $S$ has **unique sum-permutability** if there is exactly one sum-permutation for $S$ at every size $n\ge1$. Second, $S$ satisfies the **dyadic uniqueness condition** if

$$
|S\cap(n,2n]|=1\qquad\text{for every }n\ge1.
$$

Third, a sequence $(a_i)_{i\ge1}$ is **canonical** if $a_1=2$ and

$$
a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge1).
$$

A **canonical set** has the form $\{a_i:i\ge1\}\cup T$, where $(a_i)$ is canonical and $T\subseteq\{1\}$. A finite initial segment of such a sequence is a **canonical prefix**, with its last term called the maximum.

## Formalization targets

The headline theorem is the three-way equivalence

$$
\begin{aligned}
&\text{unique sum-permutability at every }n\ge1\\
&\qquad\Longleftrightarrow\quad |S\cap(n,2n]|=1\text{ for every }n\ge1\\
&\qquad\Longleftrightarrow\quad S\text{ is canonical}.
\end{aligned}
$$

The formal goal returns the conjunction of the first equivalence and the second equivalence, rather than a separate assertion for each implication. Supporting milestones cover the reflection structure of the unique permutation, the two-matching obstruction, the necessity and sufficiency directions, the determinant formula, and the exact count of restrictions to $[2,2N]$.

## Significance

The classification gives two immediately reusable descriptions of the same family. The dyadic condition is easy to test at any fixed scale, while the canonical recurrence gives an explicit construction. It supplies the powers-of-two family and the additional family $\{2^k+1:k\ge0\}$ as direct instances. For canonical sets, the unique permutation is an involution with a blockwise reflection structure. If $F(n)$ counts its fixed points, the integer indicator matrix $A_n(S)$ satisfies

$$
\det A_n(S)=(-1)^{(n-F(n))/2}\in\{-1,1\}.
$$

The doubling relation also gives exactly $N$ admissible restrictions to $[2,2N]$ for each $N\ge1$.

The accompanying Lean development already contains machine-checked proofs of every numbered theorem, lemma, proposition, and corollary in the source paper. The mission preserves that result as a reusable dependency graph rather than as one monolithic proof: definitions can be imported independently, and the main implications and structural lemmas remain separate proved nodes. Alternative proofs and genuinely sharper follow-up results can build on these interfaces without retranscribing the original development.

## Difficulty

The main obstacle is that uniqueness at one size does not by itself visibly propagate to the next. Adding either of the two new boundary values can change a previously unique matching into two distinct matchings, so a routine induction on $n$ must rule out every such extra value rather than merely extend a witness. The reflection property also mixes the action of a permutation with the action of its inverse on a different index block. Finally, the determinant statement depends on identifying the fixed-point and moved-point counts correctly; a sign computation using the wrong count would change both parity and exponent.

## Formalization scope

The Lean development uses $S:\operatorname{Set}\mathbb N$ together with the explicit positivity hypothesis $\forall x\in S,\ 0<x$ wherever the paper assumes $S\subseteq\mathbb Z_{>0}$. This excludes the non-paper case $0\in S$, which would otherwise preserve the first two conditions while falsifying the canonical description. The carrier $[n]$ is represented by `Fin n`, so formal indices are zero-based and the sum condition appears as $(i+1)+(\pi(i)+1)\in S$. Paper sequence indices start at $1$, while Lean canonical-sequence indices start at $0$; the initial condition is correspondingly `a 0 = 2`.

The interval cardinality is `Set.ncard`. The determinant exponent uses natural-number subtraction and division, with evenness proved as a separate conjunct, and the recursion statements expose the empty lower block when $a=n+1$. The principal quantification over sizes excludes $n=0$ exactly as in the paper; auxiliary determinant statements remain valid in the empty case.

The reusable interface consists of four definition bundles and twenty-nine proved theorem nodes. The definition of the selected canonical prefix includes its necessary existence proofs directly, avoiding any dependency on a `sorry` placeholder. All proofs use only the standard foundational axioms `propext`, `Classical.choice`, and `Quot.sound`.

The numbered theorem environments are fully formalized. The introductory binary-word bijection and continuum-cardinality remark, and the illustrative mixed-word examples, are not exported as separate Lean declarations and are not claimed as formalized results. Contributions that formalize those additional remarks would be new extensions, not missing steps in the headline classification.

## Selected references

- Open Math OS Formalization Project, *A Complete Classification of Sum-Target Sets Admitting a Unique Permutation for Every $n$*, 2026. [Source paper and Lean files, commit `e956b020`](https://github.com/suii00/2026-zushi-math-workshop-public/tree/e956b020e090819cddb38ff007dfc980ec3965fd).
- Zhi-Wei Sun, *On permutations of $\{1,\dots,n\}$ and related topics*, Journal of Algebraic Combinatorics 54 (2021), 1–19. [arXiv:1811.10503](https://arxiv.org/abs/1811.10503), [DOI:10.1007/s10801-021-01028-8](https://doi.org/10.1007/s10801-021-01028-8).
