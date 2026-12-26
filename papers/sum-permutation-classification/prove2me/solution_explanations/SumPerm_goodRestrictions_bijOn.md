For a set $S\subseteq\mathbb{N}$ and $n\ge1$, a **sum-permutation** for $S$ on $[n]=\{1,\ldots,n\}$ is a permutation $\pi$ such that $i+\pi(i)\in S$ for every $i\in[n]$. The formalization represents $i\in[n]$ by a zero-based finite index and evaluates the corresponding sum as $(i+1)+(\pi(i)+1)$.

A **canonical sequence** $(a_i)_{i\ge0}$ satisfies $a_0=2$ and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge0).$$
A **canonical set** is $S=\{a_i:i\ge0\}\cup T$ for such a sequence and some $T\subseteq\{1\}$. This zero-based convention is the paper's one-based convention shifted by one.

A **canonical prefix with maximum $m$** is a finite set $P=\{a_0,\ldots,a_k\}$ obtained from a canonical sequence with $a_k=m$.

For $m\ge2$, let $P(m)$ be the unique canonical prefix with maximum $m$. Let $\mathcal G_N$ be the set of restrictions $S\cap[2,2N]$ where $S\subseteq\mathbb{Z}_{>0}$ has exactly one sum-permutation on $[n]$ for every $n\ge1$. For every $N\ge1$, the map
$$m\longmapsto P(m)$$
is a bijection from $(N,2N]$ onto $\mathcal G_N$.

This states the restriction bijection directly in terms of the paper's defining uniqueness property.

## Proof idea

Use the classification equivalences in both directions to identify the restriction set defined by unique sum-permutability with the restriction set defined by canonicity. Positivity is preserved by the canonical representation. The explicit canonical-restriction bijection then applies unchanged.

## Reduction structure

The uploaded proof uses the following platform lemmas, each already verified before its parent is submitted:

- `SumPerm.canonicalRestrictions_bijOn` — Canonical restrictions biject with a dyadic interval
- `SumPerm.canonicalSet_imp_uniqueSumPerm` — Canonical sets admit a unique sum-permutation at every size
- `SumPerm.uniqueSumPerm_imp_canonicalSet` — Unique sum-permutability implies canonicity

These imported statements supply exactly the reduction steps described above; the proof does not import its own target.
