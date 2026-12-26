A **canonical sequence** $(a_i)_{i\ge0}$ satisfies $a_0=2$ and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge0).$$
A **canonical set** is $S=\{a_i:i\ge0\}\cup T$ for such a sequence and some $T\subseteq\{1\}$. This zero-based convention is the paper's one-based convention shifted by one.

For every $S\subseteq\mathbb{N}$, $S$ is canonical if and only if there is a canonical sequence $(a_i)$ such that
$$S\setminus\{1\}=\{a_i:i\ge0\}.$$

This formulation isolates the optional element $1$ and is often more convenient than carrying an auxiliary set $T\subseteq\{1\}$.

## Proof idea

A canonical sequence never contains $1$. Consequently, removing $\{1\}$ from $\operatorname{range}(a)\cup T$ leaves exactly $\operatorname{range}(a)$. Conversely, given the range equality, take $T=S\cap\{1\}$ and recover the canonical-set decomposition.

## Formalization note

This is a direct proof. Its custom definitions come from the uploaded `Definitions` bundles, and it has no theorem-node prerequisites.
