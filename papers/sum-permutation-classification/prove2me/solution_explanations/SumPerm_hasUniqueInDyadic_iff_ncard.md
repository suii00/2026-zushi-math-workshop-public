Let $S\subseteq\mathbb{N}$. The following are equivalent:

1. For every $n\ge1$, there is exactly one $a\in\mathbb{N}$ satisfying $a\in S$ and $n<a\le2n$.
2. For every $n\ge1$,
$$|S\cap(n,2n]|=1.$$

No positivity hypothesis on $S$ is needed for this equivalence. It translates between the existence–uniqueness predicate and the cardinality predicate used by the headline theorem.

## Proof idea

Apply the characterization of a set of cardinality one as a singleton. In one direction, uniqueness shows that every member of the interval equals the chosen witness; in the other, the singleton witness supplies both existence and uniqueness.

## Formalization note

This is a direct proof. Its custom definitions come from the uploaded `Definitions` bundles, and it has no theorem-node prerequisites.
