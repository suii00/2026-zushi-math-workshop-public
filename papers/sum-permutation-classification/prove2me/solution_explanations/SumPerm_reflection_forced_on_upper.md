For a set $S\subseteq\mathbb{N}$ and $n\ge1$, a **sum-permutation** for $S$ on $[n]=\{1,\ldots,n\}$ is a permutation $\pi$ such that $i+\pi(i)\in S$ for every $i\in[n]$. The formalization represents $i\in[n]$ by a zero-based finite index and evaluates the corresponding sum as $(i+1)+(\pi(i)+1)$.

A **canonical sequence** $(a_i)_{i\ge0}$ satisfies $a_0=2$ and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge0).$$
A **canonical set** is $S=\{a_i:i\ge0\}\cup T$ for such a sequence and some $T\subseteq\{1\}$. This zero-based convention is the paper's one-based convention shifted by one.

A **canonical prefix with maximum $m$** is a finite set $P=\{a_0,\ldots,a_k\}$ obtained from a canonical sequence with $a_k=m$.

Let $n\ge2$, let $P$ be a canonical prefix with maximum $a$, where $n<a\le2n$, and let $\pi$ be any sum-permutation for $P$ on $[n]$. Then
$$\pi(i)=a-i\qquad\text{whenever }a-n\le i\le n.$$

The formal statement writes the same bounds and values with zero-based indices. This identifies the permutation uniquely on the upper block.

## Proof idea

Write $a$ as the successor of the preceding prefix value $b$. Rows whose indices force a sum greater than $b$ must map to $a$, and the same argument applied to the inverse permutation forces the corresponding columns. Distinguish $a=2b-1$ from $a=2b$; the single remaining index in the odd case is forced by applying the inverse condition at $b$.

## Formalization note

This is a direct proof. Its custom definitions come from the uploaded `Definitions` bundles, and it has no theorem-node prerequisites.
