# 13 · Fool's Solitaire on a tree with one extra vertex

*Research note, 25 December 2026.* In [REGS Problem 2](https://dwest.web.illinois.edu/regs/foolsol.html), a board starts with a single hole and a peg at every other vertex. A legal jump uses a three-vertex path with occupancies $110$ and changes them to $001$. The player chooses the hole and the jumps to maximize the number $F$ of pegs left when no jump is possible. On a connected board with a hole, the terminal sets are precisely the independent sets among the reachable positions. Indeed, any occupied component of size at least two admits a jump across its boundary into a hole. Write $\alpha$ for the maximum size of an independent set.

**Theorem.** Let $G$ be a finite simple graph obtained by joining a new vertex $r$ to a set $X$ of at least two vertices of a tree $T$. Then $2F(G)\ge\alpha(G)$. Together with the [cut vertex case](trees.md), this proves the half bound for every connected graph of order at least two in which deleting one vertex leaves a forest. If $r$ has just one neighbor and $G-r$ is a tree, $G$ itself is a tree.

We use the notation and results of the [tree proof, Parts 1–4](../sprint-p13/proof_edge_sum_trees.md). In particular $F(U,v)$ fixes the initial hole at $v$, and P3 gives $2F(U,v)\ge\alpha(U)-1$ for a tree $U$. This also holds for a singleton with $F(U,v)=0$. A jump $a\to b\to c$ removes pegs at $a,b$ and fills the hole at $c$. Once $r$ is empty, play confined to $T$ gives an independent final set in $G$ whenever it does in $T$.

## Which holes can give small values?

For a tree $U$ of order at least two, let $s$ count the leaf neighbors of $v$, and let $t$ count the components $C_i$ of $U-v$ of order at least two. Put $B=\sum_i\alpha(C_i)$. Call $v$ a **support vertex** if it has a leaf neighbor. We need two consequences of the estimates in Part 2 of the tree proof.

1. If $2F(U,v)<\alpha(U)$, then $s\ge1$ and $t=1$.
2. If $2F(U,v)=\alpha(U)$ and some maximum independent set avoids $v$, then either $s\ge1$ and $t=1$, or $v$ is a leaf whose neighbor has degree two.

Indeed, $\alpha(U)\le s+B+1$, with $\alpha(U)=s+B$ whenever a maximum independent set avoids $v$. For $t=0$ all $s$ leaves survive. For positive even $t$, pairing branches by G1 and P2 gives $2F(U,v)\ge2s+B+t$. For odd $t\ge3$, G7 gives $2F(U,v)\ge2s+B+t-2$. One branch receives adjacent holes and contributes at least $\alpha(C_i)-1$ to the doubled count by D2. The other branches contribute at least $\alpha(C_j)+1$ each on average by P2, interchanging the two single-hole branches in the first triple and the roles in each further pair. Both bounds are at least $\alpha(U)$ and strictly larger when a maximum independent set avoids $v$.

For $t=1,s=0$, the vertex $v$ is a leaf. Write $s',t',B'$ for the corresponding counts at its neighbor $u$ after excluding $v$. Then $\alpha(U)=1+s'+B'$ by taking all leaves at $u$. If $t'=0$, jumping another leaf over $u$ into $v$ leaves $s'\ge1$ pegs. If $t'\ge2$ is even, G6 and G1 give $2F(U,v)\ge2s'+B'+t'$. For odd $t'$, jump the neighbor of $u$ in the first branch over $u$ into $v$, pair the other branches at $u$ and use P3 on the first. This gives $2F(U,v)\ge2s'+B'+t'$. In every case $2F(U,v)\ge\alpha(U)$, and equality requires $s'+t'=1$, so $\deg_U(u)=2$.

## Two support vertices

Suppose for a contradiction that $2F(G)<\alpha(G)$, and write $A=\alpha(T)$. For each $x\in X$, start at a different $h\in X$ and jump $x\to r\to h$. This leaves $r$ empty and $T$ with the sole hole $x$. Hence
$$
A-1\le2F(T,x)\le2F(G)<\alpha(G)\le A+1.
$$
If $A$ is odd, parity gives $2F(T,x)\le A-1$. Hence every $x\in X$ satisfies the first consequence above, and no two are adjacent by P1, which gives $F(T,x)+F(T,z)\ge A$ on every edge $xz$. If $A$ is even, $2F(T,x)=A$ for all $x\in X$ and $\alpha(G)=A+1$. Removing $r$ from a maximum independent set of $G$ gives a maximum independent set of $T$ avoiding all of $X$. Thus the second consequence applies. In particular, every nonleaf in $X$ is a support vertex with just one nonleaf neighbor.

Suppose $x,z\in X$ are two such support vertices. If they are adjacent, $A$ must be even and $T$ consists of $xz$ and their leaves. A maximum independent set avoiding $x,z$ must contain all the leaves, so $X=\{x,z\}$. Start at a leaf $\ell$ of $x$ and jump $z\to x\to\ell$. All leaves and $r$ survive, a contradiction.

Otherwise let $L$ count all leaves at $x,z$. Removing $x,z$ and these leaves gives a nonempty tree $R$ containing the unique nonleaf neighbor $w$ of $z$. Indeed, the two deleted stars hang from the two ends of the remaining $x$–$z$ path, possibly at the same vertex. Exchanging either center for its leaves shows $A=L+\alpha(R)$. Pick a leaf $b$ of $z$. Starting with hole $r$, play
$$
b\to z\to r,\qquad x\to r\to z,\qquad w\to z\to b.
$$
Now $r,x,z$ are empty, all $L$ leaves are isolated and $R$ has just the hole $w$. By P3,
$$
2F(G)\ge 2L+\alpha(R)-1=A+L-1\ge A+1,
$$
again a contradiction.

## A leaf in the attachment set

It remains to consider a leaf $x\in X$. Thus $A$ is even, its neighbor $y$ has degree two, and $y\notin X$ since a maximum independent set avoiding $x$ must contain $y$. Let $d$ be the other neighbor of $y$ and put $D=T-\{x,y\}$. Then $A=1+\alpha(D)$, since at most one of $x,y$ can be taken, and $x$ is compatible with all of $D$. Choose $z\in X-\{x\}$, so $z\in D$.

From hole $x$ in $T$, the jump $d\to y\to x$ isolates $x$ and leaves $D$ with hole $d$. From hole $r$ in $G$, the jumps $y\to x\to r$, $z\to r\to x$ isolate $x$ and leave $D$ with hole $z$. Consequently
$$
2\max\{F(D,d),F(D,z)\}\le 2F(G)-2=A-2<\alpha(D).
$$
Here $D$ cannot be a singleton, since then $z=d$ and $T$ would be a three-vertex path with both leaves in $X$, contrary to the maximum independent set avoiding $X$.

By the first consequence, $d,z$ are support vertices in $D$, each with just one nonleaf neighbor. They are distinct, since $d$ has two nonleaf neighbors in $T$ after restoring $y,x$, and hence cannot belong to $X$. They are nonadjacent by P1 in $D$. As before, delete these two vertices and their $L\ge2$ leaves from $D$ to get a nonempty tree $R$, with $\alpha(D)=L+\alpha(R)$. Write $w$ for the nonleaf neighbor of $z$ in $D$ and $b$ for one of its leaves. From hole $r$ in $G$ play
$$
b\to z\to r,\qquad x\to r\to z,\qquad d\to y\to x,\qquad w\to z\to b.
$$
The first two jumps empty $r,x,b$. The third fills $x$ and empties $d,y$, leaving $w,z$ available for the last jump. Now $r,y,d,z$ are empty, $x$ and all $L$ leaves are isolated, and $R$ has hole $w$. Thus
$$
2F(G)\ge 2+2L+\alpha(R)-1=A+L>A,
$$
the final contradiction. $\square$

## The forest case

For completeness, suppose $G-r$ is disconnected with $s$ singleton components and nontrivial trees $T_1,\ldots,T_t$. Set $B=\sum_i\alpha(T_i)$. Then $\alpha(G)\le s+B+1$, and $\alpha(G)\le s+B$ if $s>0$ since a singleton can replace $r$.

In each tree pick a neighbor $x_i$ of $r$, then a neighbor $y_i$ of $x_i$ within the tree with $F(T_i,x_i)+F(T_i,y_i)\ge\alpha(T_i)+1$ by P2. With $r$ empty, a pair of full trees can be started by $y_i\to x_i\to r$ followed by $x_j\to r\to x_i$. This restores the hole at $r$, with holes $y_i,x_j$ in the two trees. Swapping the trees gives $x_i,y_j$. The better choice guarantees at least $\alpha(T_i)+\alpha(T_j)+2$ in the doubled count. Each tree is then played internally.

For even $t$ start with hole $r$ and pair all trees, obtaining $2F(G)\ge2s+B+t$. For odd $t$ choose the initial hole $h$ among neighbors of $r$ outside $T_1$ and jump $x_1\to r\to h$. By P3 in $T_1$ and pairing the rest we get $2F(G)\ge2s+B+t-2$. This suffices since $t=1$ forces $s\ge1$. $\square$

## Checks and scope

The [finite check](apex.py) adds a vertex with at least two neighbors to each tree through order eight, using every eligible subset in one representative of each tree class. Of 7,448 presentations, seven cannot be settled by simply opening a single hole at the best attachment and playing within the tree. Searching all terminal plays confirms the bound in every case. Run `python3.12 -B review/apex.py` from the repository root. The last line should be `total 7448 7 1`, where the final number counts equality. Presentations may give isomorphic boards.

The [tree formalization](../lean/problem13-all-trees/AllTrees.lean) covers the simultaneous tree inequalities. The structural deductions above and the extension to $G$ are paper proofs. The argument, independent searches for mistakes and code were produced by AI. Novelty and human expert review remain open.
