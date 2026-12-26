A **canonical sequence** $(a_i)_{i\ge0}$ satisfies $a_0=2$ and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge0).$$
A **canonical set** is $S=\{a_i:i\ge0\}\cup T$ for such a sequence and some $T\subseteq\{1\}$. This zero-based convention is the paper's one-based convention shifted by one.

A **canonical prefix with maximum $m$** is a finite set $P=\{a_0,\ldots,a_k\}$ obtained from a canonical sequence with $a_k=m$.

For $m\ge2$, let $P(m)$ denote the unique canonical prefix with maximum $m$; outside this domain the formal definition returns $\varnothing$. Let $\mathcal R_N$ be the set of restrictions $S\cap[2,2N]$ as $S$ ranges over canonical sets. For every $N\ge1$, the map
$$m\longmapsto P(m)$$
is a bijection from $(N,2N]$ onto $\mathcal R_N$.

This is the explicit bijection behind the exact count of canonical restrictions.

## Proof idea

First identify the image of $(N,2N]$ under $m\mapsto P(m)$ with the restriction set. A canonical set restricts to a canonical prefix, while every such prefix extends to its full canonical sequence. Injectivity follows because $m$ is recovered as the maximum of $P(m)$; surjectivity is the image identification.

## Reduction structure

The uploaded proof uses the following platform lemmas, each already verified before its parent is submitted:

- `SumPerm.canonicalPrefix_unique` — Uniqueness of a canonical prefix with a prescribed maximum
- `SumPerm.canonicalSeq_unique_in_dyadic` — The unique dyadic element of a canonical sequence
- `SumPerm.isCanonicalSet_iff_sdiff` — Canonical sets by removing the optional element one

These imported statements supply exactly the reduction steps described above; the proof does not import its own target.
