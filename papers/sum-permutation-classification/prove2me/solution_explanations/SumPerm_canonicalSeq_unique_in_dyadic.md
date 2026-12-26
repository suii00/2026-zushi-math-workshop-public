A **canonical sequence** $(a_i)_{i\ge0}$ satisfies $a_0=2$ and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge0).$$
A **canonical set** is $S=\{a_i:i\ge0\}\cup T$ for such a sequence and some $T\subseteq\{1\}$. This zero-based convention is the paper's one-based convention shifted by one.

For every canonical sequence $(a_i)$ and every $n\ge1$, there is exactly one index $k$ such that
$$n<a_k\le2n.$$

This is the sequence-level interval property underlying the dyadic characterization of canonical sets.

## Proof idea

Choose the least index $k$ with $n<a_k$. If $k=0$, then $a_k=2\le2n$; otherwise minimality gives $a_{k-1}\le n$, hence $a_k\le2a_{k-1}\le2n$. Every later term is strictly above $2n$ by the recurrence and monotonicity, which proves uniqueness.

## Formalization note

This is a direct proof. Its custom definitions come from the uploaded `Definitions` bundles, and it has no theorem-node prerequisites.
