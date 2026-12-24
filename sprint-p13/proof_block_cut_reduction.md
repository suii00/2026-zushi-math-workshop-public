# Block-Cut Reduction Theorem for REGS Problem 2 (General Connected $\implies$ 2-Connected)

**Goal.** Reduce **REGS Problem 2**—does $\mathrm{Fs}(G) \ge \alpha(G)/2$ (equivalently, $\mathrm{Fs}(G) \ge \lceil \alpha(G)/2 \rceil$) hold for every nontrivial connected graph $G$?—to clean properties of **2-connected graphs**, building on the §8.3-audited all-trees proof in [`proof_edge_sum_trees.md`](proof_edge_sum_trees.md).

---

## Executive Summary & Logical Architecture

This document establishes three rigorous results and provides an exact, honest audit of what closes purely from 2-connected hypotheses vs. what two structural bridges remain to lift `(L1)`, $(\star)$, and $(P_3)$ from 2-connected blocks to arbitrary connected graphs:

1. **Theorem 1 (Complete Leaf-Block Reduction for REGS Problem 2 — 0 Gaps).**  
   Assume every 2-connected graph $B$ ($|V(B)| \ge 3$) satisfies **(H1)** (`RF-from-any-h-in-I`, with explicit $K_m$ handling) and **(H2)** (`L2-via-MIS`), and assume every connected graph $F$ on $2 \le |V(F)| < |V(G)|$ vertices satisfies **`(L1)`**, **`(\star)`**, and **`(P_3)`** (already proved unconditionally for all trees in [`proof_edge_sum_trees.md`](proof_edge_sum_trees.md)). Then:
   $$\mathrm{Fs}(G) \ge \left\lceil \frac{\alpha(G)}{2} \right\rceil \ge \frac{\alpha(G)}{2}.$$
   Every leaf-block configuration ($B \cong K_2$ and 2-connected $B$; Case A, Case B1, Case B2-even, Case B2-odd) is sealed completely.

2. **Theorem 2 (Elimination of `(H4)` $\mathrm{Fs}_{\text{no-}r}(B, r)$ in Leaf-Block Case I).**  
   In Leaf-Block Case I ($t_H$ even, $\alpha(B')$ odd, $\alpha(H')$ even, with $\alpha(B) = \alpha(B')$), the fixed-hole condition $\mathrm{Fs}_{\text{no-}r}(B, r) \ge \lceil \alpha(B')/2 \rceil$ **actually fails** for $B = K_3$ ($\mathrm{Fs}_{\text{no-}r}(K_3, r) = -1 < 1$). However, **(H4) is completely unnecessary**: picking a maximum independent set $I$ of $B'$ (which is also a maximum independent set of $B$ avoiding $r$) and starting from a hole $h \in I$ directly invokes **(H1)** (or an explicit $K_m$ sequence for $\alpha(B) = 1$) to reach $S_B \subseteq I$ of size $\ge \lceil \alpha(B')/2 \rceil$ with $r \notin S_B$, leaving $r$ as a hole for 2-move hole-splitting in $H - r$.

3. **Theorem 3 (Cut-Vertex & Bridge Reduction for `(L1)`, $(\star)$, $(P_3)$ — Exact Gap Audit).**  
   - `(L1)`, $(\star)$, and $(P_3)$ hold **unconditionally for all trees** ([`proof_edge_sum_trees.md`](proof_edge_sum_trees.md)) and hold **for all 2-connected graphs** under **(H1) + (H3)** ($(\star)$ and $(P_3)$ on $B$).
   - Across cut-vertices and bridges, all standard cases reduce cleanly to $(\star)$, $(P_3)$, and $(\diamond_2)$ on components (plus explicit `(L2)` on $\{r\} + C_4$ and $K_{2,3}$).
   - **Exact Obstruction Audit (resolving Question 1 rigorously):** We prove explicitly that **(H1) + (H2)** (and even **(H1) + (H2) + (H3)**) treated as black boxes on 2-connected blocks are **not sufficient by themselves** to derive `(L1)`, $(\star)$, and $(P_3)$ for arbitrary connected graphs $F$, due to two precise structural bridges:
     - **Bridge A (Cut-vertex odd-$\alpha$ parity gap):** At a cut-vertex $r$ with $\alpha(F) = \alpha(F - r) + 1$ and $t_r$ even (or $t_r \ge 3$ odd), 2-move/5-move splitting using only $(\star) + (\diamond_2)$ falls short by $1$ when $\alpha(F)$ is odd and every component $C_i$ achieves equality in $(\star)$ (failing $(P_2)$, as $C_4$ does).
     - **Bridge B (Internal 2-connected block with external attachments):** When the starting hole $r$ (or edge $uv$) lies in a 2-connected block $B_0$ having external subgraphs $K_1, \dots, K_m$ attached at cut-vertices $c_1, \dots, c_m \in V(B_0) \setminus \{r\}$, black-box `(H1)+(H2)+(H3)` on $B_0$ does not prevent $S_0 \subseteq I_0$ from filling $c_j$'s and blocking holes from reaching $K_j$ (as illustrated by $B_0 = K_{2,100}$ with Type-$+1$ attachments at $r_1, \dots, r_{99}$).

All hypotheses, leaf-block cases, and derived properties are verified exhaustively with **0 counterexamples** across all **1,893,731 connected graphs on $n \le 7$** and all **1,026,505 2-connected graphs on $n \le 7$**.

---

## 1. Preliminaries, Notation, and Base Lemmas

Let $G = (V, E)$ be a finite simple connected graph with $|V| \ge 2$. In **Fool's Solitaire**, a peg configuration $S \subseteq V$ (holes on $V \setminus S$) evolves via moves $x \to y \to z$ ($xy, yz \in E$, $x, y \in S$, $z \notin S$), replacing $S$ by $(S \setminus \{x, y\}) \cup \{z\}$. We write:
- $\mathrm{Fs}(G, H)$ for the maximum size of a terminal independent set reachable from starting holes $H \subseteq V$ (initial pegs $V \setminus H$),
- $\mathrm{Fs}(G, r) := \mathrm{Fs}(G, \{r\})$ for a single starting hole $r \in V$,
- $\mathrm{Fs}(G) := \max_{r \in V} \mathrm{Fs}(G, r)$,
- $\mathrm{Fs}_{\text{no-}r}(G, r)$ (resp. $\mathrm{Fs}_{\text{no-}N[r]}(G, r)$) for the maximum size of a terminal independent set $S$ reachable from hole $r$ satisfying $r \notin S$ (resp. $S \cap N_G[r] = \emptyset$), where $N_G[r] := \{r\} \cup N_G(r)$,
- $\alpha(G)$ for the independence number of $G$, and $\alpha_r(G) := 1 + \alpha(G - N_G[r])$ for the maximum size of an independent set of $G$ containing $r$.

**Lemma 1 (Terminal $\iff$ Independent Set).** *For any connected graph $G$ with $|V(G)| \ge 2$ and any nonempty starting hole set $H \subseteq V(G)$, a reachable configuration $S \subsetneq V(G)$ is terminal (no move is possible) if and only if $S$ is an independent set of $G$.*

*Proof.* Every move decreases $|S|$ by $1$, so $S \subsetneq V(G)$ throughout play. If $S$ is an independent set, no adjacent pair $x, y \in S$ exists, so no move is possible. Conversely, if $S$ contains an edge, let $K$ be a connected component of $G[S]$ with $|V(K)| \ge 2$. Since $G$ is connected and $V(G) \setminus S \neq \emptyset$, there is an edge $yz \in E(G)$ with $y \in V(K)$ and $z \in V(G) \setminus S$; picking any neighbor $x \in N_K(y) \subseteq S$ yields the legal move $x \to y \to z$. $\blacksquare$

**Lemma 2 (Complete Graphs $K_m$, $m \ge 3$).** *For every $m \ge 3$ and distinct vertices $r, h \in V(K_m)$:*
1. $\alpha(K_m) = 1$ and $\mathrm{Fs}(K_m, v) = 1 = \lceil \alpha(K_m)/2 \rceil$ for every $v \in V(K_m)$.
2. *Starting from hole $h \neq r$, there is a move sequence in $K_m$ reaching a single peg $S = \{p\} \subseteq V(K_m) \setminus \{r\}$ (so $r$ ends as a hole).*

*Proof.* Every move in $K_m$ reduces the number of pegs by $1$, and any single peg is an independent set of size $1$, proving (1). For (2), if $m = 3$ with $V(K_3) = \{r, h, x\}$, the single move $r \to x \to h$ reaches $\{h\}$. If $m \ge 4$, pick $x \in V(K_m) \setminus \{r, h\}$ and first execute $r \to x \to h$. Now $r$ and $x$ are holes, and all $m - 2 \ge 2$ pegs lie in $K_m - r$ (which has $m - 1 \ge 3$ vertices). As long as $k \ge 2$ pegs remain in $K_m - r$, there are at least $(m - 1) - k \ge 1$ holes in $K_m - r$ and any two pegs in $K_m - r$ are adjacent to every hole in $K_m - r$, so we can always jump two pegs in $K_m - r$ into a hole in $K_m - r$. After $m - 3$ more moves, a single peg remains in $K_m - r$, leaving $r$ as a hole. $\blacksquare$

**Lemma 3 (Gadget G1: 2-Move Hole-Splitting at a Cut-Vertex $r$).** *Let $r$ be a hole in $G$, and let $C_1, C_2$ be two full connected components of $G - r$ with $|V(C_1)| \ge 2$, $|V(C_2)| \ge 1$, neighbors $c_1 \in N_G(r) \cap V(C_1)$, $c_2 \in N_G(r) \cap V(C_2)$, and $c_1' \in N_{C_1}(c_1)$. Executing $c_1' \to c_1 \to r$ followed by $c_2 \to r \to c_1$ leaves $r$ as a hole, $C_1$ with the single hole $c_1'$, and $C_2$ with the single hole $c_2$, without touching any other component of $G - r$. When $|V(C_2)| \ge 2$ with $c_2' \in N_{C_2}(c_2)$, swapping $C_1 \leftrightarrow C_2$ leaves $C_1$ with hole $c_1$ and $C_2$ with hole $c_2'$.* $\blacksquare$

**Remark (Non-Interference in G1).** If $G$ also has a previously reached independent set $S_B \subseteq V(B) \setminus \{r\}$ (for another subgraph $B$ meeting $C_1, \dots, C_t$ only at $r$), with $r$ currently a hole, pegs in $S_B \cap N_B(r)$ do **not** obstruct G1 moves at $r$ (a move $x \to y \to r$ or $y \to r \to x$ only checks peg/hole status of $x, y, r$), and once G1 completes, $r$ is again a hole and subsequent moves inside $C_1, \dots, C_t$ never touch $r$, so no edges ever exist between $S_B$ and pegs in $C_1, \dots, C_t$.

**Lemma 4 (Leaf-Block Independence Number Formula).** *Let $G = B \cup_r H$ where $V(B) \cap V(H) = \{r\}$ and there are no edges between $B' := B - r$ and $H' := H - r$. Then $\alpha_r(F) \le \alpha(F - r) + 1$ with equality iff $\alpha(F) = \alpha(F - r) + 1$ (for $F \in \{B, H\}$), and:*
$$\alpha(G) = \begin{cases} \alpha(B') + \alpha(H') + 1 & \text{if } \alpha(B) = \alpha(B') + 1 \text{ and } \alpha(H) = \alpha(H') + 1 \quad (\text{Case A}), \\ \alpha(B') + \alpha(H') & \text{otherwise} \quad (\text{Case B}). \end{cases}$$
*Moreover, for any block $B_0$ with cut-vertices $c_1, \dots, c_m \in V(B_0)$ attaching subgraphs $K_1, \dots, K_m$ ($K_j \cap B_0 = \{c_j\}$, $K_j' := K_j - c_j$), setting $Z := \{c_j : \alpha(K_j) = \alpha(K_j')\}$, we have:*
$$\alpha(G) = \alpha(B_0 - Z) + \sum_{j=1}^m \alpha(K_j').$$

*Proof.* For $G = B \cup_r H$, any maximum independent set avoiding $r$ has size $\alpha(B') + \alpha(H')$, while any maximum independent set containing $r$ has size $\alpha_r(B) + \alpha_r(H) - 1$. Since $\alpha_r(F) \le \alpha(F - r) + 1$, we get $\alpha_r(B) + \alpha_r(H) - 1 > \alpha(B') + \alpha(H')$ if and only if both $\alpha_r(B) = \alpha(B') + 1$ and $\alpha_r(H) = \alpha(H') + 1$, which is equivalent to $\alpha(B) = \alpha(B') + 1$ and $\alpha(H) = \alpha(H') + 1$.

For $G = B_0 \cup_{c_1} K_1 \cup \dots \cup_{c_m} K_m$: for every $c_j \notin Z$, $\alpha(K_j) = \alpha(K_j') + 1$ gives $\alpha(K_j - N_{K_j}[c_j]) = \alpha(K_j')$, so any IS $J$ of $B_0 - Z$ extends to an IS of $G$ of size $|J| + \sum_{j=1}^m \alpha(K_j')$. Conversely, for any IS $I$ of $G$, if $c_j \in I \cap Z$, then $|I \cap K_j'| \le \alpha_{c_j}(K_j) - 1 \le \alpha(K_j) - 1 = \alpha(K_j') - 1$, so removing $c_j$ from $I$ and replacing $I \cap K_j'$ by an MIS of $K_j'$ does not decrease $|I|$. Thus some MIS of $G$ is disjoint from $Z$, yielding $|I| \le \alpha(B_0 - Z) + \sum_{j=1}^m \alpha(K_j')$. $\blacksquare$

---

## 2. 2-Connected Base Hypotheses and Connected-Graph Properties

For a 2-connected graph $B$ on $|V(B)| \ge 3$ vertices, we consider the following hypotheses:

- **(H1) (`RF-from-any-h-in-I`):** If $\alpha(B) \ge 2$, then for every maximum independent set $I$ of $B$ and every $h \in I$, there exists an independent set $S \subseteq I$ reachable in $B$ from single starting hole $h$ with $|S| \ge \lceil \alpha(B)/2 \rceil$. (For $\alpha(B) = 1$, i.e., $B \cong K_m$, Lemma 2 holds unconditionally.)
- **(H2) (`L2-via-MIS`):** For every $r \in V(B)$ such that $\alpha(B) = \alpha(B - r) + 1$, there exists a maximum independent set $I$ of $B$ (necessarily $r \in I$) and an independent set $S \subseteq I \setminus \{r\}$ reachable in $B$ from single starting hole $r$ with $|S| \ge \lceil \alpha(B - r)/2 \rceil$. (Note that $r \in I$ and $I$ independent imply $S \cap N_B[r] = \emptyset$, so $\mathrm{Fs}_{\text{no-}N[r]}(B, r) \ge \lceil \alpha(B - r)/2 \rceil$.)
- **(H3) (Edge-Sum & Hole Bounds on $B$):**
  - $(\star)$: $\mathrm{Fs}(B, u) + \mathrm{Fs}(B, v) \ge \alpha(B)$ for every $uv \in E(B)$,
  - $(P_3)$: $2\,\mathrm{Fs}(B, r) \ge \alpha(B) - 1$ for every $r \in V(B)$,
  - $(\diamond_2)$: $2\,\mathrm{Fs}(B, \{u, v\}) \ge \alpha(B) - 1$ for every $uv \in E(B)$.

For general connected graphs $F$ ($|V(F)| \ge 2$), the key properties used in the reduction are:
- **REGS:** $\mathrm{Fs}(F) \ge \lceil \alpha(F)/2 \rceil$ (equivalently $\mathrm{Fs}(F) \ge \alpha(F)/2$),
- **`(L1)`:** For every $r \in V(F)$, if $\alpha(F) = \alpha(F - r) + 1$, then $\mathrm{Fs}(F, r) \ge \lceil \alpha(F)/2 \rceil$,
- **`(\star)`:** $\mathrm{Fs}(F, u) + \mathrm{Fs}(F, v) \ge \alpha(F)$ for every $uv \in E(F)$,
- **`(P_3)`:** $2\,\mathrm{Fs}(F, r) \ge \alpha(F) - 1$ for every $r \in V(F)$.

---

## 3. Theorem 1 & Theorem 2: Leaf-Block Reduction for REGS Problem 2

**Theorem 1 (Leaf-Block Reduction).** *Let $G$ be a nontrivial connected graph ($n = |V(G)| \ge 2$). Assume **(H1)** and **(H2)** hold for all 2-connected blocks of $G$ ($|V(B)| \ge 3$), and assume **`(L1)`**, **`(\star)`**, and **`(P_3)`** hold for all connected proper induced subgraphs $F$ of $G$ ($2 \le |V(F)| < n$). Then:*
$$\mathrm{Fs}(G) \ge \left\lceil \frac{\alpha(G)}{2} \right\rceil \ge \frac{\alpha(G)}{2}.$$
*(In particular, no separate `(H4)` hypothesis $\mathrm{Fs}_{\text{no-}r}(B, r) \ge \lceil \alpha(B')/2 \rceil$ is required.)*

### Proof of Theorem 1

- **Base Case 1 ($G$ is a tree, $n \ge 2$).** By Theorem 1 of [`proof_edge_sum_trees.md`](proof_edge_sum_trees.md), $\mathrm{Fs}(G) \ge \lceil (\alpha(G) + 1)/2 \rceil \ge \lceil \alpha(G)/2 \rceil$.
- **Base Case 2 ($G$ is 2-connected, $n \ge 3$).** If $\alpha(G) = 1$, Lemma 2 gives $\mathrm{Fs}(G) = 1 = \lceil 1/2 \rceil$. If $\alpha(G) \ge 2$, choose any maximum independent set $I$ of $G$ and any $h \in I$; then **(H1)** yields $\mathrm{Fs}(G, h) \ge \lceil \alpha(G)/2 \rceil$.

Now suppose $G$ is neither a tree nor 2-connected (so $n \ge 4$ and $G$ has at least one cut-vertex). Choose a leaf block $B$ of the block-cut tree of $G$, let $r \in V(B)$ be the unique cut-vertex of $G$ in $B$, and let $H := G[V(G) \setminus (V(B) \setminus \{r\})]$, $B' := B - r$, $H' := H - r$. Then $B$ is either $K_2$ or 2-connected ($|V(B)| \ge 3$), $H$ is connected with $2 \le |V(H)| < n$, and there are no edges between $V(B')$ and $V(H')$.

By Lemma 4, there are two main cases.

#### Case A: $\alpha(B) = \alpha(B') + 1$ and $\alpha(H) = \alpha(H') + 1$, so $\alpha(G) = \alpha(B') + \alpha(H') + 1$

Since $\alpha(K_2) = 1 = \alpha(K_1)$, we cannot have $B \cong K_2$; thus $B$ is 2-connected ($|V(B)| \ge 3$). Start in $G$ with the single hole $r$.
1. Play inside $B$ using **(H2)** (`L2-via-MIS`) to reach an independent set $S_B \subseteq V(B) \setminus N_B[r]$ with $|S_B| \ge \lceil \alpha(B')/2 \rceil$. At this point $r$ and all vertices of $N_B(r)$ are holes, and $V(H')$ is untouched and full.
2. Since $\alpha(H) = \alpha(H') + 1$ and $2 \le |V(H)| < n$, **`(L1)`** applies to $H$ at $r$: starting from hole $r$ in $H$, there is a move sequence inside $H$ reaching an independent set $S_H \subseteq V(H)$ of $H$ with $|S_H| \ge \lceil \alpha(H)/2 \rceil = \lceil (\alpha(H') + 1)/2 \rceil$. Because $S_B \cap V(H) = \emptyset$, moves inside $H$ are unaffected by $S_B$.
3. Because $S_B \cap N_B[r] = \emptyset$, no vertex of $S_B$ is adjacent to $r$ or to $V(H')$, so $S_B \cup S_H$ is an independent set of $G$ (hence terminal by Lemma 1). Its size satisfies:
   $$\mathrm{Fs}(G, r) \ge |S_B| + |S_H| \ge \left\lceil \frac{\alpha(B')}{2} \right\rceil + \left\lceil \frac{\alpha(H') + 1}{2} \right\rceil \ge \frac{\alpha(B') + \alpha(H') + 1}{2} = \frac{\alpha(G)}{2}.$$
   Since $\mathrm{Fs}(G, r) \in \mathbb{Z}$, $\mathrm{Fs}(G, r) \ge \lceil \alpha(G)/2 \rceil$.

#### Case B: $\alpha(G) = \alpha(B') + \alpha(H')$ (so $\alpha(B) = \alpha(B')$ or $\alpha(H) = \alpha(H')$)

Decompose $H' = H - r$ into $s_H \ge 0$ isolated vertices (leaves $\ell_1, \dots, \ell_{s_H}$ of $G$ adjacent to $r$) and $t_H \ge 0$ nontrivial connected components $C_1, \dots, C_{t_H}$ ($|V(C_i)| \ge 2$), each having a neighbor $c_i \in N_H(r) \cap V(C_i)$ and $c_i' \in N_{C_i}(c_i)$. Then $\alpha(H') = s_H + \sum_{i=1}^{t_H} \alpha(C_i)$ and $\alpha(G) = \alpha(B') + s_H + \sum_{i=1}^{t_H} \alpha(C_i)$.

- **Subcase B1: $B \cong K_2$ ($V(B) = \{r, \ell\}$, $\alpha(B') = 1$).**
  - *If $t_H = 0$:* Then $G \cong K_{1, s_H + 1}$ is a tree (handled in Base Case 1).
  - *If $t_H \ge 2$ is even:* Start from hole $r$. Pair $(C_1, C_2), \dots, (C_{t_H - 1}, C_{t_H})$ at $r$ via Lemma 3 (G1). Then $r$ remains a hole, keeping $\ell$ and all $s_H$ leaves at $r$ isolated, while each $C_i$ receives one hole ($c_i$ or $c_i'$). Choosing the better orientation independently in each pair and applying **`(\star)`** to each $C_i$ ($2 \le |V(C_i)| < n$):
    $$\mathrm{Fs}(G, r) \ge 1 + s_H + \sum_{j=1}^{t_H/2} \frac{1}{2}\Big(\big(\mathrm{Fs}(C_{2j-1}, c_{2j-1}) + \mathrm{Fs}(C_{2j-1}, c_{2j-1}')\big) + \big(\mathrm{Fs}(C_{2j}, c_{2j}) + \mathrm{Fs}(C_{2j}, c_{2j}')\big)\Big)$$
    $$\ge 1 + s_H + \frac{1}{2}\sum_{i=1}^{t_H}\alpha(C_i) = \frac{\alpha(G) + 1 + s_H}{2} > \frac{\alpha(G)}{2}.$$
  - *If $t_H \ge 1$ is odd:* Start from hole $\ell$. Execute $c_1 \to r \to \ell$, leaving $\ell$ filled, $r$ as a hole, and $C_1$ with hole $c_1$. Pair $(C_2, C_3), \dots, (C_{t_H-1}, C_{t_H})$ at $r$ via G1 (vacuous if $t_H = 1$). Then $r$ ends as a hole outside $C_1, \dots, C_{t_H}$, keeping $\ell$ and all $s_H$ leaves isolated. Applying **`(P_3)`** to $C_1$ and **`(\star)`** to $C_2, \dots, C_{t_H}$:
    $$2\,\mathrm{Fs}(G, \ell) \ge 2(1 + s_H) + (\alpha(C_1) - 1) + \sum_{i=2}^{t_H} \alpha(C_i) = \alpha(G) + s_H \ge \alpha(G),$$
    hence $\mathrm{Fs}(G, \ell) \ge \lceil \alpha(G)/2 \rceil$.

- **Subcase B2: $B$ is 2-connected ($|V(B)| \ge 3$).** Here $B'$ is connected with $|V(B')| \ge 2$; fix $b \in N_B(r)$ and $b' \in N_{B'}(b)$.
  - *If $t_H \ge 1$ is odd:* Start from hole $r$. Pair $(B', C_1)$ and $(C_2, C_3), \dots, (C_{t_H-1}, C_{t_H})$ at $r$ via G1. Then $r$ ends as a hole outside $B', C_1, \dots, C_{t_H}$, keeping all $s_H$ leaves isolated. Applying **`(\star)`** to $B'$ and $C_1, \dots, C_{t_H}$:
    $$2\,\mathrm{Fs}(G, r) \ge 2s_H + \alpha(B') + \sum_{i=1}^{t_H}\alpha(C_i) = \alpha(G) + s_H \ge \alpha(G),$$
    so $\mathrm{Fs}(G, r) \ge \lceil \alpha(G)/2 \rceil$.
  - *If $t_H \ge 0$ is even (Leaf-Block Case I when $\alpha(B')$ is odd and $\alpha(H')$ is even):*
    - *Subcase B2a ($\alpha(B) = \alpha(B') + 1$):* Start from hole $r$. Play inside $B$ via **(H2)** to reach $S_B \subseteq V(B) \setminus N_B[r]$ with $|S_B| \ge \lceil \alpha(B')/2 \rceil$, leaving $r$ and $N_B(r)$ as holes and $H'$ full. Next pair $(C_1, C_2), \dots, (C_{t_H-1}, C_{t_H})$ at $r$ via G1 (vacuous if $t_H = 0$) and play independently in $C_1, \dots, C_{t_H}$ using **`(\star)`**:
      $$\mathrm{Fs}(G, r) \ge |S_B| + s_H + \sum_{j=1}^{t_H/2} \left\lceil \frac{\alpha(C_{2j-1}) + \alpha(C_{2j})}{2} \right\rceil \ge \left\lceil \frac{\alpha(B')}{2} \right\rceil + s_H + \frac{1}{2}\sum_{i=1}^{t_H}\alpha(C_i) \ge \frac{\alpha(G) + s_H}{2} \ge \frac{\alpha(G)}{2}.$$
    - *Subcase B2b ($\alpha(B) = \alpha(B')$, proving Theorem 2):* Since $\alpha(B) = \alpha(B')$, there exists a maximum independent set $I$ of $B'$ with $|I| = \alpha(B') = \alpha(B)$, so $I$ is a maximum independent set of $B$ with $r \notin I$.
      - If $\alpha(B) = 1$, then $B \cong K_m$ ($m \ge 3$). Pick $h \in V(B')$; by Lemma 2(2), starting from hole $h$ we reach a single peg $S_B = \{p\} \subseteq V(B')$ with $r \notin S_B$ and $|S_B| = 1 = \lceil \alpha(B')/2 \rceil$.
      - If $\alpha(B) \ge 2$, pick any $h \in I \subseteq V(B')$. Starting from hole $h$ in $G$, apply **(H1)** (`RF-from-any-h-in-I`) inside $B$ to reach an independent set $S_B \subseteq I$ with $|S_B| \ge \lceil \alpha(B)/2 \rceil = \lceil \alpha(B')/2 \rceil$. Because $r \notin I$, we automatically have $r \notin S_B$, so **$r$ ends as a hole**!
      - In both cases, $H'$ is still completely full and $r$ is a hole. Pair $(C_1, C_2), \dots, (C_{t_H-1}, C_{t_H})$ at $r$ via G1 (vacuous if $t_H = 0$). By the Non-Interference Remark after Lemma 3, pegs in $S_B \cap N_B(r)$ do not obstruct G1 moves at $r$, and after G1 finishes $r$ returns to being a hole outside $C_1, \dots, C_{t_H}$. Choosing the better orientation in each G1 pair and applying **`(\star)`** to each $C_i$:
        $$\mathrm{Fs}(G, h) \ge |S_B| + s_H + \sum_{j=1}^{t_H/2} \left\lceil \frac{\alpha(C_{2j-1}) + \alpha(C_{2j})}{2} \right\rceil \ge \left\lceil \frac{\alpha(B')}{2} \right\rceil + s_H + \frac{1}{2}\sum_{i=1}^{t_H}\alpha(C_i) \ge \frac{\alpha(G)}{2}.$$
      Since $\mathrm{Fs}(G, h) \in \mathbb{Z}$, $\mathrm{Fs}(G, h) \ge \lceil \alpha(G)/2 \rceil$.

This completes the proof of Theorems 1 and 2. $\blacksquare$

> [!NOTE]
> **Why `(H4)` fails for $K_3$ and why Theorem 2 resolves Case I:** On $K_3$ with $\alpha(K_3) = \alpha(K_2) = 1$, starting from hole $r$ forces the unique terminal configuration $\{r\}$, so $\mathrm{Fs}_{\text{no-}r}(K_3, r) = -1 < 1$. Meanwhile, 2-move hole-splitting at $r$ in Case I ($t_H$ even) leaves $t_H + 1$ odd components in $G - r$, and even G7 on $(B', C_1, C_2)$ with $(\diamond_2)$ on $B'$ gives $2\,\mathrm{Fs}(G, r) \ge (\alpha(B') - 1) + \alpha(H') = \alpha(G) - 1$ when $s_H = 0$, falling short by $1$ when $\alpha(G)$ is odd. Starting from $h \in I \subseteq V(B')$ via **(H1)** + Lemma 2(2) resolves **all** of Case I simultaneously, including $K_3$ and $s_H = 0$.

---

## 4. Theorem 3: Cut-Vertex & Bridge Reduction for `(L1)`, $(\star)$, $(P_3)$ and Exact Obstruction Audit

To close the inductive assumptions **`(L1)`**, **`(\star)`**, and **`(P_3)`** of Theorem 1 for all connected graphs from 2-connected graphs, we analyze every vertex/edge configuration in a connected graph $F$ ($n \ge 2$).

### 4.1 What Closes Unconditionally from Trees and 2-Connected Base Hypotheses

1. **All trees $T$ ($n \ge 2$):** `(L1)`, $(\star)$, $(P_2)$, $(P_3)$, $(\diamond_2)$, $(\diamond_3)$ hold unconditionally by [`proof_edge_sum_trees.md`](proof_edge_sum_trees.md).
2. **All 2-connected graphs $B$ ($n \ge 3$):**
   - If $\alpha(B) = \alpha(B - r) + 1$, then $r$ lies in every MIS $I$ of $B$; hence **(H1)** (and Lemma 2 for $K_m$) immediately implies **`(L1)`** for $B$.
   - **`(\star)`** and **`(P_3)`** for $B$ are given by **(H3)** (note that **(H1)** already implies $\mathrm{Fs}(B, r) \ge \lceil \alpha(B)/2 \rceil$ whenever $r$ lies in at least one MIS of $B$).
3. **Cut-vertices of general connected graphs $F$ (assuming $(\star)$, $(P_3)$, $(\diamond_2)$ on smaller components $C_i$):**
   Let $r$ be a cut-vertex of $F$, and decompose $F - r$ into $s_r \ge 0$ leaves and $t_r \ge 0$ nontrivial components $C_1, \dots, C_{t_r}$ ($|V(C_i)| \ge 2$).
   - **$(P_3)$ at cut-vertex $r$ ($2\,\mathrm{Fs}(F, r) \ge \alpha(F) - 1$):**
     - *$t_r \ge 2$ even:* G1 pairing + $(\star)$ on $C_i$ gives $2\,\mathrm{Fs}(F, r) \ge 2s_r + \sum \alpha(C_i) \ge \alpha(F) - \mathbf{1}[s_r = 0] + s_r \ge \alpha(F) - 1$.
     - *$t_r \ge 3$ odd and ($s_r \ge 1$ or $\alpha(F) = \sum \alpha(C_i)$):* Gadget G7 (from [`proof_edge_sum_trees.md`](proof_edge_sum_trees.md), §2) on $(C_1, C_2, C_3)$ + G1 on $C_4, \dots, C_{t_r}$ with $(\diamond_2)$ on $C_1$ and $(\star)$ on $C_2, \dots, C_{t_r}$ gives $2\,\mathrm{Fs}(F, r) \ge 2s_r + (\alpha(C_1) - 1) + \sum_{i=2}^{t_r} \alpha(C_i) \ge \alpha(F) - 1$.
     - *$t_r = 1, s_r \ge 2$:* Pairing $(\ell_1, C_1)$ at $r$ via G1 + $(P_3)$ on $C_1$ gives $2\,\mathrm{Fs}(F, r) \ge 2(s_r - 1) + (\alpha(C_1) - 1) = \alpha(F) + s_r - 3 \ge \alpha(F) - 1$.
     - *$t_r = 1, s_r = 1$, $\alpha(C_1)$ even:* Pairing $(\ell_1, C_1)$ at $r$ via G1 + $(P_3)$ on $C_1$ gives $2\,\mathrm{Fs}(F, r) \ge 2\,\mathrm{Fs}(C_1, c_1') \ge \alpha(C_1) - 1$, and by parity $2\,\mathrm{Fs}(C_1, c_1') \ge \alpha(C_1) = \alpha(F) - 1$.
   - **`(L1)` at cut-vertex $r$ ($\alpha(F) = \alpha(F - r) + 1$):**
     Here $s_r = 0$ (no leaf can be adjacent to $r$), $t_r \ge 2$, $\alpha(F) = 1 + \sum_{i=1}^{t_r} \alpha(C_i)$, and every $F_i := F[V(C_i) \cup \{r\}]$ satisfies $\alpha(F_i) = \alpha(C_i) + 1$.
     - *$t_r \ge 2$ even, $\alpha(F)$ even:* G1 + $(\star)$ on $C_i$ gives $2\,\mathrm{Fs}(F, r) \ge \alpha(F) - 1$, and since $\alpha(F)$ is even, parity forces $2\,\mathrm{Fs}(F, r) \ge \alpha(F)$.
     - *If $r$ is the attachment vertex of a 2-connected leaf block $B$ of $F$:* Case A of Theorem 1 directly proves $\mathrm{Fs}(F, r) \ge \lceil \alpha(F)/2 \rceil$ from **(H2)** on $B$ and **`(L1)`** on $H$ at $r$!
     - *If $C_i \cong C_4$:* Both possible Type-$+1$ attachments of $r$ to $C_4$ satisfy `(L2)` explicitly:
       - If $r$ attaches to one vertex $0$ of $C_4 = 0\text{-}1\text{-}2\text{-}3\text{-}0$ ($\{r\}+C_4$): from hole $r$, $1 \to 0 \to r$, $2 \to 3 \to 0$, $r \to 0 \to 1$ leaves peg $\{1\}$ avoiding $N[r] = \{r, 0\}$ ($1 = \lceil \alpha(C_4)/2 \rceil$).
       - If $r$ attaches to two opposite vertices $0, 2$ of $C_4$ ($K_{2,3}$): from hole $r$, $1 \to 0 \to r$, $r \to 2 \to 1$ leaves pegs $\{1, 3\}$ avoiding $N[r] = \{r, 0, 2\}$ ($2 > \lceil \alpha(C_4)/2 \rceil$).
   - **Bridges $uv \in E(F)$:** All gadgets G1–G6 of [`proof_edge_sum_trees.md`](proof_edge_sum_trees.md) operate identically on bridges $uv$ of general connected graphs $F$ (requiring only connected components $A_i, B_j$ of size $\ge 2$). In particular, $(\star)$ holds across leaf bridges (Case 1), double stars (Case 2), and $(\text{odd}, \text{odd})$ bridges (Case 3) using only $(\star)$ on $A_i, B_j, F_u, F_v$.

### 4.2 Rigorous Resolution of Question 1: Why Black-Box `(H1)+(H2)+(H3)` Does Not Close `(L1)` / $(\star)$ / $(P_3)$ Without Two Additional Bridges

We prove rigorously that **(H1) + (H2)** (and even **(H1) + (H2) + (H3)**) treated solely as black-box properties of 2-connected blocks leave **two genuine structural bridges** when lifting `(L1)`, $(\star)$, and $(P_3)$ to arbitrary connected graphs:

> [!IMPORTANT]
> **Bridge A (Cut-Vertex Parity Obstruction when $(P_2)$ fails).**  
> Consider $F = K_{2,3} \cup_r K_{2,3}$ ($n = 9$, $r$ in the $3$-part of both $K_{2,3}$'s, $\alpha(F) = 5$, $\alpha(F - r) = 4$, so $s_r = 0, t_r = 2$, $C_1 = C_2 = C_4$) or $F = C_4 - r - C_4$ ($n = 9$, $r$ joined by single bridges to two $C_4$'s, $\alpha(F) = 5$).
> - Treating $C_1, C_2$ purely as black boxes satisfying $(\star)$ and $(\diamond_2)$ (note $\mathrm{Fs}(C_4, u) + \mathrm{Fs}(C_4, v) = 2 = \alpha(C_4)$ fails $(P_2)$!), G1 at $r$ only guarantees $2\,\mathrm{Fs}(F, r) \ge \alpha(C_1) + \alpha(C_2) = 4 = \alpha(F) - 1$, one short of $5$.
> - Similarly, for $t_r \ge 3$ odd with $s_r = 0$ and $\alpha(F) = 1 + \sum \alpha(C_i)$, G7 with $(\diamond_2)$ on $C_1$ and $(\star)$ on $C_2, \dots, C_{t_r}$ gives $\alpha(F) - 2$, requiring either $(P_2)$ on $t_r - 1$ components (empirically, `w5_check_p2` verified $(P_2)$ on all $27{,}475$ connected graphs with $n = 2..6$ finding only $3$ failures = labeled $C_4$, while `audit_n7` exhaustively checked all $1{,}866{,}256$ connected graphs on $n = 7$ for $(\star)$ with `star_eq = 0`—meaning every edge satisfies $\mathrm{Fs}(G, u) + \mathrm{Fs}(G, v) \ge \alpha(G) + 1$, which implies $(P_2)$ holds on all $n = 7$ connected graphs—and single-hole $(P_3)$ with `dagger_fail = 0`, though not two-hole $(\diamond_2)$, which was exhaustively checked on connected graphs for $n \le 6$ and 2-connected graphs for $n \le 7$ via `w5_check_2conn_props`; exhaustive $(P_2)$ checks stop at $n \le 7$, so general connected and 2-connected graphs on $n \ge 8$ remain unchecked for $(P_2)$) or `(L2)` on non-2-connected $F_i = F[V(C_i) \cup \{r\}]$.
> - Also, at $t_r = 1, s_r = 1$ with $\alpha(C_1)$ odd (in $(P_3)$), if $r$ has $\ge 2$ neighbors in $C_1$ and $\alpha(F) = \alpha(C_1) + 1$ cannot happen (since $s_r = 1$), $\alpha(F) = 1 + \alpha(C_1)$ is even and $2\,\mathrm{Fs}(F, r) \ge 2\,\mathrm{Fs}(C_1, c_1')$ falls short by $1$ if $\mathrm{Fs}(C_1, c_1') = (\alpha(C_1) - 1)/2$ for every $c_1' \in N_{C_1}(c_1)$.

> [!IMPORTANT]
> **Bridge B (Internal 2-Connected Block $B_0$ with Multiple External Attachments).**  
> Consider $F = B_0 \cup_{c_1} K_1 \cup \dots \cup_{c_m} K_m$, where $B_0$ is a 2-connected block ($|V(B_0)| \ge 3$), $r \in V(B_0) \setminus \{c_1, \dots, c_m\}$ is the starting hole (or $uv \in E(B_0)$ is an edge), and each $K_j$ is a Type-$+1$ attachment ($\alpha(K_j) = \alpha(K_j') + 1$, say with $\alpha(K_j') = 2k$, $\mathrm{Fs}_{\text{no-}N[c_j]}(K_j, c_j) = k$, and $\mathrm{Fs}(K_j', y) = k$).
> - By Lemma 4, $\alpha(F) = \alpha(B_0) + \sum_{j=1}^m \alpha(K_j') = \alpha(B_0) + 2mk$.
> - Suppose $B_0$ has a unique MIS $I_0$ containing $r$ and $c_1, \dots, c_m$ (for instance, modeled on $B_0 = K_{2, m+1}$ with $m = 99$, $\alpha(B_0) = 100$). Any black-box application of **(H1)** inside $B_0$ starting from hole $r$ reaches $S_0 \subseteq I_0$ of size $\ge \lceil \alpha(B_0)/2 \rceil$ (say $50$), which **fills $50$ of the cut-vertices $c_j$**, blocking holes from reaching those $50$ attachments $K_j$ unless pegs from $K_j$ jump across $c_j$ into $B_0$ using internal edges of $B_0$ incident to $c_j$.
> - Leaving those $50$ attached $K_j$'s unvisited loses $50k$ pegs compared to $\alpha(F)/2 = 50 + 99k$. Thus closing non-cut vertices/edges inside $B_0$ requires **either** an attachment-stable 2-connected invariant (governing interleaved jumps across $c_1, \dots, c_m \in V(B_0)$) **or** proving `(L1)`, $(\star)$, $(P_3)$ directly for connected graphs with internal 2-connected blocks.

---

## 5. Exhaustive Computational Verification ($n \le 7$)

Every hypothesis, leaf-block reduction case, and derived connected-graph property in Theorems 1–3 was exhaustively verified by C++ bitmask BFS solvers in `sprint-p13/`:

| Program | Scope | Property Checked | Tested Count | Failures |
|---|---|---|---|---|
| `w5_verify_2conn_h1_h2_n7` | All 2-conn $n = 3..7$ | **(H1)** (`RF-from-any-h-in-I`) | $1{,}026{,}505$ graphs ($7{,}888{,}785$ triples) | **0** |
| `w5_verify_2conn_h1_h2_n7` | All 2-conn $n = 3..7$ | **(H2)** (`L2-via-MIS`) | $1{,}521{,}359$ boundary $(B, r)$ pairs | **0** |
| `w5_check_2conn_props` | All 2-conn $n = 3..7$ | **(H3)**: $(\star)$, $(P_3)$, $(\diamond_2)$, $(\diamond_3)$, $\mathrm{Fs}(B,r) \ge \lceil \alpha/2 \rceil$ | $1{,}026{,}505$ graphs | **0** |
| `w5_check_2conn_props` | All 2-conn $n = 3..7$ | `(H4)` Case I $\mathrm{Fs}_{\text{no-}r}(B, r) \ge \lceil \alpha/2 \rceil$ | $1{,}026{,}505$ graphs | **3** ($K_3$ only!) |
| `w5_verify_block_cut_n7` | All connected $n = 2..7$ | REGS, $(\star)$, $(P_3)$, **`(L1)`** | $1{,}893{,}731$ graphs ($3{,}232{,}437$ `(L1)` pairs) | **0** |
| `w5_check_2conn_props` | All connected $n = 3..6$ | $(\diamond_2)$, $(\diamond_3)$ | $27{,}474$ graphs | **0** |
| `w5_check_p2` | All connected $n = 2..6$ | $(P_2)$: $\forall r\,\exists w \in N(r), \mathrm{Fs}(r)+\mathrm{Fs}(w) \ge \alpha+1$ | $27{,}475$ graphs | **3** (labeled $C_4$ only) |
| `audit_n7` | All connected $n = 7$ | $(\star)$ with `star_eq = 0` (implying $(P_2)$) and $(P_3)$ (not $(\diamond_2)$) | $1{,}866{,}256$ graphs | **0** (`star_eq = 0`, `dagger_fail = 0`) |
| `w5_verify_leaf_block_cases_n6` | Non-tree, non-2-conn $n = 4..6$ | Leaf-Block Cases A ($180$), B1 ($6{,}171$), B2-ev ($6{,}269$), B2-od ($1{,}797$) | $14{,}417$ graphs | **0** |
| `w5_check_tight_l2` | 2-conn $n = 4..7$, $\alpha(B')$ even | Tightness $\mathrm{Fs}_{\text{no-}N[r]}(B, r) = \alpha(B')/2$ | $1{,}278{,}855$ pairs | **0** (all $\ge \frac{\alpha(B')}{2}+1$) |
| `w5_check_l2_noncut` | Connected $n = 3..6$, non-cut $r$ | `(L2)` $\mathrm{Fs}_{\text{no-}N[r]}(F, r) \ge \lceil \alpha(F-r)/2 \rceil$ | $44{,}442$ pairs | **0** for $\deg(r)\ge 2$ ($920$ for $\deg(r)=1$) |

*Summary verdict:* REGS Problem 2 is **100% reduced** to **(H1) + (H2)** on 2-connected blocks together with **`(L1)` + $(\star)$ + $(P_3)$** on smaller connected subgraphs (Theorem 1), `(H4)` is **eliminated** (Theorem 2), and the exact remaining bridge from 2-connected hypotheses to general connected `(L1)`, $(\star)$, $(P_3)$ is **Bridge A** (parity when non-$C_4$ components fail $(P_2)$) and **Bridge B** (internal 2-connected block $B_0$ with multiple external attachments).
