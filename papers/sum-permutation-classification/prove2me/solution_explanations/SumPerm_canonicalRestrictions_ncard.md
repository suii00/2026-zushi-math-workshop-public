A **canonical sequence** $(a_i)_{i\ge0}$ satisfies $a_0=2$ and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge0).$$
A **canonical set** is $S=\{a_i:i\ge0\}\cup T$ for such a sequence and some $T\subseteq\{1\}$. This zero-based convention is the paper's one-based convention shifted by one.

Let $\mathcal R_N=\{S\cap[2,2N]:S\text{ is canonical}\}$. For every $N\ge1$,
$$|\mathcal R_N|=N.$$

The cardinality is finite and is represented by `Set.ncard` in the formal statement.

## Proof idea

Transport cardinality along the explicit bijection from $(N,2N]$ to the restriction set. The image has the same cardinality as the interval, and the finite integer interval $(N,2N]$ has exactly $N$ elements.

## Reduction structure

The uploaded proof uses the following platform lemmas, each already verified before its parent is submitted:

- `SumPerm.canonicalRestrictions_bijOn` — Canonical restrictions biject with a dyadic interval

These imported statements supply exactly the reduction steps described above; the proof does not import its own target.
