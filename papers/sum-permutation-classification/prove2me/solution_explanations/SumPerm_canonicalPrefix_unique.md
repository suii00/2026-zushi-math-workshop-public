A **canonical sequence** $(a_i)_{i\ge0}$ satisfies $a_0=2$ and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge0).$$
A **canonical set** is $S=\{a_i:i\ge0\}\cup T$ for such a sequence and some $T\subseteq\{1\}$. This zero-based convention is the paper's one-based convention shifted by one.

A **canonical prefix with maximum $m$** is a finite set $P=\{a_0,\ldots,a_k\}$ obtained from a canonical sequence with $a_k=m$.

For every natural number $m$ and all sets $P_1,P_2\subseteq\mathbb{N}$, if both are canonical prefixes with maximum $m$, then
$$P_1=P_2.$$

Thus the notation $P(m)$ is well-defined whenever such a prefix exists. For $m<2$, the hypotheses are vacuous.

## Proof idea

Use strong induction on $m$. The only canonical prefix with maximum $2$ is $\{2\}$. For $m>2$, removing the maximum leaves a prefix with maximum $\lfloor(m+1)/2\rfloor$, independently of the chosen prefix; the induction hypothesis identifies the two reduced prefixes, and restoring $m$ finishes the argument.

## Formalization note

This is a direct proof. Its custom definitions come from the uploaded `Definitions` bundles, and it has no theorem-node prerequisites.
