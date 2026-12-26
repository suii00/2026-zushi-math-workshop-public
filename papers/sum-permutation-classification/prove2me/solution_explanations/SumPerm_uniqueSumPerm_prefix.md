For a set $S\subseteq\mathbb{N}$ and $n\ge1$, a **sum-permutation** for $S$ on $[n]=\{1,\ldots,n\}$ is a permutation $\pi$ such that $i+\pi(i)\in S$ for every $i\in[n]$. The formalization represents $i\in[n]$ by a zero-based finite index and evaluates the corresponding sum as $(i+1)+(\pi(i)+1)$.

A **canonical sequence** $(a_i)_{i\ge0}$ satisfies $a_0=2$ and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge0).$$
A **canonical set** is $S=\{a_i:i\ge0\}\cup T$ for such a sequence and some $T\subseteq\{1\}$. This zero-based convention is the paper's one-based convention shifted by one.

A **canonical prefix with maximum $m$** is a finite set $P=\{a_0,\ldots,a_k\}$ obtained from a canonical sequence with $a_k=m$.

Suppose $S$ has exactly one sum-permutation on $[n]$ for every $n\ge1$. Then for each $n\ge1$ there exists $a$ such that
$$n<a\le2n,$$
and $S\cap[2,2n]$ is a canonical prefix with maximum $a$.

No positivity hypothesis is required for this prefix statement.

## Proof idea

Induct on $n$. At $n=1$, uniqueness forces $2\in S$ and the prefix is $\{2\}$. In the step, split the new interval into the old prefix and a subset $E$ of the two new boundary values. If $E$ is nonempty, the Two-Matching Lemma contradicts uniqueness; hence $E$ is empty. The remaining boundary element, when present, is precisely an admissible successor of the old maximum.

## Reduction structure

The uploaded proof uses the following platform lemmas, each already verified before its parent is submitted:

- `SumPerm.two_matchings_of_extra` — The Two-Matching Lemma

These imported statements supply exactly the reduction steps described above; the proof does not import its own target.
