Let $\alpha$ be a finite type with decidable equality, let $\pi$ be a permutation of $\alpha$, and let $m$ be the cardinality of its moved-point set $\{x:\pi(x)\ne x\}$. If $\pi(\pi(x))=x$ for every $x$, then $m$ is even and
$$\operatorname{sgn}(\pi)=(-1)^{m/2}.$$

In particular, $m=0$ gives the identity permutation and sign $1$. This converts an involution's cycle structure into the exponent used in the determinant formula.

## Proof idea

Proceed by strong induction on the number $m$ of moved points. If $m=0$, the permutation is the identity. Otherwise choose $a$ and $b=\pi(a)\ne a$, and compose with the transposition $(a\ b)$ so that these two points become fixed. The new involution has $m-2$ moved points and opposite sign, so the induction hypothesis gives both conclusions.

## Formalization note

This is a direct proof. Its custom definitions come from the uploaded `Definitions` bundles, and it has no theorem-node prerequisites.
