A **canonical sequence** $(a_i)_{i\ge0}$ satisfies $a_0=2$ and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge0).$$
A **canonical set** is $S=\{a_i:i\ge0\}\cup T$ for such a sequence and some $T\subseteq\{1\}$. This zero-based convention is the paper's one-based convention shifted by one.

A **canonical prefix with maximum $m$** is a finite set $P=\{a_0,\ldots,a_k\}$ obtained from a canonical sequence with $a_k=m$.

Let $P$ be a canonical prefix with maximum $m$, and let $n'\ge1$ satisfy $n'<m$. Then there exists an integer $m'$ such that
$$n'<m'\le2n',$$
and $P\cap[2,2n']$ is a canonical prefix with maximum $m'$.

This truncation statement supplies the smaller canonical prefix needed by the reflection and two-matching arguments.

## Proof idea

Take the least index $j$ with $n'<a_j$. Minimality gives $a_{j-1}\le n'$ when $j>0$, and the recurrence then yields $a_j\le2n'$. Strict monotonicity shows that no later term lies in $[2,2n']$, so the truncated set is exactly the prefix ending at $a_j$.

## Formalization note

This is a direct proof. Its custom definitions come from the uploaded `Definitions` bundles, and it has no theorem-node prerequisites.
