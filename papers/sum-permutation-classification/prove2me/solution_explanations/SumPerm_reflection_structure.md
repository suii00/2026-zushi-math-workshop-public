For a set $S\subseteq\mathbb{N}$ and $n\ge1$, a **sum-permutation** for $S$ on $[n]=\{1,\ldots,n\}$ is a permutation $\pi$ such that $i+\pi(i)\in S$ for every $i\in[n]$. The formalization represents $i\in[n]$ by a zero-based finite index and evaluates the corresponding sum as $(i+1)+(\pi(i)+1)$.

A **canonical sequence** $(a_i)_{i\ge0}$ satisfies $a_0=2$ and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge0).$$
A **canonical set** is $S=\{a_i:i\ge0\}\cup T$ for such a sequence and some $T\subseteq\{1\}$. This zero-based convention is the paper's one-based convention shifted by one.

A **canonical prefix with maximum $m$** is a finite set $P=\{a_0,\ldots,a_k\}$ obtained from a canonical sequence with $a_k=m$.

Let $n\ge1$, let $P$ be a canonical prefix with maximum $a$, where $n<a\le2n$, and suppose $S\cap[2,2n]=P$. Let $\pi$ be a sum-permutation for $S$ on $[n]$, and let $\pi'$ be a sum-permutation for $P$ on $[a-n-1]$. Then
$$\pi(i)=a-i\quad(a-n\le i\le n),$$
and $\pi$ agrees with $\pi'$ on $[1,a-n-1]$. The lower interval is empty when $a=n+1$.

The formal statement gives both block formulas simultaneously.

## Proof idea

Paste $\pi'$ on the lower block to the upper reflection. Uniqueness in the Reflection Lemma identifies the given $\pi$ with this pasted permutation. Evaluating the pasted map on the two blocks gives precisely the two claimed formulas.

## Reduction structure

The uploaded proof uses the following platform lemmas, each already verified before its parent is submitted:

- `SumPerm.reflection_unique` — The Reflection Lemma: existence and uniqueness

These imported statements supply exactly the reduction steps described above; the proof does not import its own target.
