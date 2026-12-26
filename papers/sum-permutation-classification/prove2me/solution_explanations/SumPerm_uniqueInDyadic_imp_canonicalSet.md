A **canonical sequence** $(a_i)_{i\ge0}$ satisfies $a_0=2$ and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge0).$$
A **canonical set** is $S=\{a_i:i\ge0\}\cup T$ for such a sequence and some $T\subseteq\{1\}$. This zero-based convention is the paper's one-based convention shifted by one.

Let $S\subseteq\mathbb{Z}_{>0}$. If for every $n\ge1$ there is exactly one $a\in S$ with $n<a\le2n$, then $S$ is canonical.

Positivity is an explicit hypothesis: it excludes the irrelevant element $0$, which would otherwise distinguish the natural-number encoding from the paper's setting.

## Proof idea

Let $f(m)$ be the unique element of $S\cap(m,2m]$, and generate a sequence recursively by applying $f$ starting at $2$. Uniqueness at $a_i-1$ forces each successor to be either $2a_i-1$ or $2a_i$. The resulting increasing sequence exhausts $S\setminus\{1\}$: for any $x$, choose the first sequence term at least $x$ and apply interval uniqueness again.

## Reduction structure

The uploaded proof uses the following platform lemmas, each already verified before its parent is submitted:

- `SumPerm.isCanonicalSet_iff_sdiff` — Canonical sets by removing the optional element one

These imported statements supply exactly the reduction steps described above; the proof does not import its own target.
