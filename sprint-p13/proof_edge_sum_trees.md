# Complete Proof of Edge-Sum Conjecture $(\star)$ and $\mathrm{Fs}(T) \ge \frac{\alpha(T)+1}{2}$ for All Trees

> **Correction, 2026-12-25.** Part 3, Case 1 with a leaf at $v$ formerly jumped over the hole $v$. The replacement uses two legal plays on smaller trees. See also [the independent Lean proof](../lean/problem13-all-trees/AllTrees.lean#L6422) and the [finite check](../review/tree_moves.py). The move counts in the titles of G7 and G8 have been corrected.


**Result.** For every tree $T$ on $n \ge 2$ vertices:
1. **(Conjecture $(\star)$)** $\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v) \ge \alpha(T)$ for every edge $uv \in E(T)$.
2. **(Strengthened Neighbor Bound $(\star\star)$)** For every vertex $r \in V(T)$, there exists $w \in N_T(r)$ such that $\mathrm{Fs}(T, r) + \mathrm{Fs}(T, w) \ge \alpha(T) + 1$.
3. **(REGS Problem 2 for All Trees)** $\mathrm{Fs}(T) \ge \left\lceil \frac{\alpha(T) + 1}{2} \right\rceil > \frac{\alpha(T)}{2}$.

---

## 1. Preliminaries and Notation

Let $G = (V, E)$ be a finite simple graph. In **Fool's Solitaire**, a configuration is a subset $S \subseteq V$ of vertices occupied by pegs (while $V \setminus S$ are holes). A move chooses $x, y, z \in V$ such that $xy, yz \in E$, $x, y \in S$, and $z \notin S$, and replaces $S$ by $(S \setminus \{x, y\}) \cup \{z\}$ (denoted $x \to y \to z$). For any connected graph $G$ with $|V| \ge 2$, a configuration $S \subsetneq V$ is **terminal** (no move is possible) if and only if $S$ is an **independent set** in $G$ (if $S$ contains an edge, some connected component of $G[S]$ of size $\ge 2$ has a neighbor in the nonempty hole set $V \setminus S$, enabling a move). In particular, any independent set reachable from a starting hole set $H \subseteq V$ gives a valid lower bound $\mathrm{Fs}(G, H) \ge |S|$, where $\mathrm{Fs}(G, H)$ denotes the maximum size of an independent set reachable from initial configuration $V \setminus H$.

We write:
- $\mathrm{Fs}(G, r) := \mathrm{Fs}(G, \{r\})$ for a single starting hole $r \in V$,
- $\mathrm{Fs}(G, \{u, v\})$ for two adjacent starting holes $u, v$ ($uv \in E$),
- $\mathrm{Fs}(G) := \max_{r \in V} \mathrm{Fs}(G, r)$,
- $\alpha(G)$ for the independence number of $G$.

### Tree Decomposition Notation
- **At a vertex $r \in V(T)$:** Removing $r$ from $T$ leaves $s_r \ge 0$ isolated vertices (leaves of $T$ adjacent to $r$) and $t_r \ge 0$ nontrivial connected components $C_1, \dots, C_{t_r}$ ($|V(C_i)| \ge 2$). For each $i$, let $c_i \in V(C_i)$ be the unique neighbor of $r$ in $C_i$. Since $C_i$ is nontrivial, $N_{C_i}(c_i) \neq \emptyset$.
  - Any independent set $I$ of $T$ satisfies: if $r \notin I$, $|I| \le s_r + \sum_{i=1}^{t_r} \alpha(C_i)$; if $r \in I$, $|I| \le 1 + \sum_{i=1}^{t_r} \alpha(C_i - c_i) \le 1 + \sum_{i=1}^{t_r} \alpha(C_i)$. Moreover, if $s_r \ge 1$, replacing $r$ by a leaf at $r$ shows $\alpha(T) = s_r + \sum_{i=1}^{t_r} \alpha(C_i)$. In all cases:
    $$\alpha(T) \le s_r + \mathbf{1}[s_r = 0] + \sum_{i=1}^{t_r} \alpha(C_i).$$

- **At an edge $uv \in E(T)$:** Removing $uv$ splits $T$ into two subtrees $T_u$ (containing $u$) and $T_v$ (containing $v$).
  - In $T_u - u$, let there be $s_u \ge 0$ isolated vertices (leaves of $T$ adjacent to $u$) and $t_u \ge 0$ nontrivial components $A_1, \dots, A_{t_u}$ ($|V(A_i)| \ge 2$), with $a_i \in N_T(u) \cap V(A_i)$.
  - In $T_v - v$, let there be $s_v \ge 0$ isolated vertices (leaves of $T$ adjacent to $v$) and $t_v \ge 0$ nontrivial components $B_1, \dots, B_{t_v}$ ($|V(B_j)| \ge 2$), with $b_j \in N_T(v) \cap V(B_j)$.
  - For any maximum independent set $I$ of $T$:
    1. If $u, v \notin I$: $\alpha(T) = s_u + s_v + \sum_{i=1}^{t_u} \alpha(A_i) + \sum_{j=1}^{t_v} \alpha(B_j)$.
    2. If $u \in I$ (hence $v \notin I$ and no leaf at $u$ is in $I$):
       $\alpha(T) = 1 + \sum_{i=1}^{t_u} \alpha(A_i - a_i) + s_v + \sum_{j=1}^{t_v} \alpha(B_j) \le \min\!\big(\alpha(T_u),\, 1 + \sum_{i=1}^{t_u}\alpha(A_i)\big) + s_v + \sum_{j=1}^{t_v}\alpha(B_j)$.
    3. If $v \in I$ (symmetric):
       $\alpha(T) \le s_u + \sum_{i=1}^{t_u}\alpha(A_i) + \min\!\big(\alpha(T_v),\, 1 + \sum_{j=1}^{t_v}\alpha(B_j)\big)$.
    Notice that if $s_u \ge 1$ and $s_v \ge 1$, then $\alpha(T) = s_u + s_v + \sum_{i=1}^{t_u}\alpha(A_i) + \sum_{j=1}^{t_v}\alpha(B_j)$; and in all cases,
    $$\alpha(T) \le s_u + s_v + \mathbf{1}[s_u = 0 \text{ or } s_v = 0] + \sum_{i=1}^{t_u}\alpha(A_i) + \sum_{j=1}^{t_v}\alpha(B_j).$$

Because Fool's Solitaire moves inside vertex-disjoint subtrees $C_i$ whose attachment vertices to the rest of $T$ are separated by holes never interfere, playing optimal independent-set sequences independently in each separated subtree yields a valid terminal independent set on the union. Moreover, an isolated peg $p$ remains valid (i.e., stays a peg and forms no edge with pegs in the final configuration) **only when all neighbors of $p$ lie outside the subtrees in which subsequent moves are played**, so those neighbors remain holes and cannot be refilled.

---

## 2. Move Gadgets

We list the local move sequences used throughout the proof. In every gadget, all vertices mentioned are assumed initially filled unless stated to be holes; all untouched components remain full, and any vertex ending as a hole isolates its adjacent untouched leaves or subtrees.

1. **Gadget G1 (2-Move Hole-Splitting at $r$, Theorem 2 of Wave 1).**
   *Precondition:* $r$ is a hole; $C_1, C_2$ are full components of $T - r$ with $|V(C_1)| \ge 2$, neighbors $x_1 \in C_1, x_2 \in C_2$ of $r$, and $x_1' \in N_{C_1}(x_1)$.
   *Moves:* $x_1' \to x_1 \to r$, then $x_2 \to r \to x_1$.
   *Effect:* $r$ returns to being a hole; $C_1$ has a single hole at $x_1'$ (with $x_1$ filled); $C_2$ has a single hole at $x_2$.
   *(When $|V(C_2)| \ge 2$ as well, swapping the roles of $C_1, C_2$ gives $C_1$ hole $x_1$ and $C_2$ hole $x_2'$ for any chosen $x_2' \in N_{C_2}(x_2)$.)*

2. **Gadget G2 (3-Move Edge-to-Pair Splitting from hole $u$ across $uv$).**
   *Precondition:* $u$ is a hole; $v$ is filled; $B_1, B_2$ are full nontrivial components of $T_v - v$ with $b_2' \in N_{B_2}(b_2)$.
   *Moves:* $b_1 \to v \to u$, then $b_2' \to b_2 \to v$, then $u \to v \to b_2$.
   *Effect:* **Both $u$ and $v$ become holes**; $B_1$ has a single hole at $b_1$; $B_2$ has a single hole at $b_2'$; $T_u - u$ is untouched. (Swapping $B_1 \leftrightarrow B_2$ gives $b_1'$ in $B_1$ and $b_2$ in $B_2$.)

3. **Gadget G3 (4-Move Bridge-Splitting $(x; B_1, B_2)$ from hole $v$ across $uv$).**
   *Precondition:* $v$ is a hole; $u$ is filled and has a filled neighbor $x \in V(T_u)$; $B_1, B_2$ are full nontrivial components of $T_v - v$ with $b_2' \in N_{B_2}(b_2)$.
   *Moves:* $x \to u \to v$, then $b_1 \to v \to u$, then $b_2' \to b_2 \to v$, then $v \to u \to x$.
   *Effect:* **Both $u$ and $v$ become holes**; $x$ is refilled (so $T_u - u$ is completely full again!); $B_1$ has a single hole at $b_1$; $B_2$ has a single hole at $b_2'$. (Swapping $B_1 \leftrightarrow B_2$ gives $b_1'$ and $b_2$.)

4. **Gadget G4 (4-Move $(A_1, A_2; B_1)$-Splitting from hole $u$ across $uv$).**
   *Precondition:* $u$ is a hole; $v$ is filled; $A_1, A_2$ at $u$ and $B_1$ at $v$ are full nontrivial components, with $a_2' \in N_{A_2}(a_2)$.
   *Moves:* $b_1 \to v \to u$, then $a_1 \to u \to v$, then $a_2' \to a_2 \to u$, then $v \to u \to a_2$.
   *Effect:* **Both $u$ and $v$ become holes**; $A_1$ has a single hole at $a_1$; $A_2$ has a single hole at $a_2'$; $B_1$ has a single hole at $b_1$; all other components and leaves at $u, v$ are untouched. (Swapping $A_1 \leftrightarrow A_2$ gives $a_1'$ in $A_1$ and $a_2$ in $A_2$.)

5. **Gadget G5 (3-Move $\ell_v$-Sacrifice Splitting from hole $u$ across $uv$).**
   *Precondition:* $u$ is a hole; $v$ is filled; $\ell_v$ is a filled leaf at $v$; $B_1$ is a full nontrivial component at $v$ with $b_1' \in N_{B_1}(b_1)$.
   *Moves:* $\ell_v \to v \to u$, then $b_1' \to b_1 \to v$, then $u \to v \to b_1$.
   *Effect:* **Both $u$ and $v$ become holes**; $\ell_v$ becomes a hole; $B_1$ has a single hole at $b_1'$; all other components and leaves at $u, v$ are untouched.

6. **Gadget G6 (3-Move Neighbor-to-Pair Splitting from hole $v$).**
   *Precondition:* $v$ is a hole; $u \in N_T(v)$ is filled; $A_1, A_2$ are full nontrivial components at $u$ (in $T_u - u$) with $a_2' \in N_{A_2}(a_2)$.
   *Moves:* $a_1 \to u \to v$, then $a_2' \to a_2 \to u$, then $v \to u \to a_2$.
   *Effect:* **Both $u$ and $v$ become holes**; $A_1$ has hole $a_1$; $A_2$ has hole $a_2'$; all other components and leaves at $u$ and $v$ are untouched (including any filled leaves or components at $v$). (Swapping $A_1 \leftrightarrow A_2$ gives $a_1'$ and $a_2$.)

7. **Gadget G7 (4 moves plus 2 per further pair, $(C_1, C_2, C_3)$-Splitting at hole $r$, for $t_r \ge 3$ odd).**
   *Precondition:* $r$ is a hole; $C_1, C_2, C_3$ (and any further pairs $C_4, \dots, C_{t_r}$) are full nontrivial components of $T - r$, with $c_1' \in N_{C_1}(c_1)$ and $c_3' \in N_{C_3}(c_3)$.
   *Moves:*
   1. Apply G1 to $(C_1, C_2)$ at $r$: $c_1' \to c_1 \to r$, then $c_2 \to r \to c_1$. ($r$ is a hole; $C_1$ has hole $c_1'$ with $c_1$ filled; $C_2$ has hole $c_2$.)
   2. Pair any remaining components $(C_4, C_5), \dots, (C_{t_r-1}, C_{t_r})$ at $r$ via G1. ($r$ stays a hole.)
   3. $c_3' \to c_3 \to r$, then $c_1 \to r \to c_3$.
   *Effect:* $r$ is a hole; $C_1$ has **two adjacent holes $\{c_1, c_1'\}$**; $C_2$ has a single hole at $c_2$; $C_3$ has a single hole at $c_3'$; $C_4, \dots, C_{t_r}$ each have a single hole; all $s_r$ leaves at $r$ are untouched.

8. **Gadget G8 (5 moves plus 2 per further pair, $(D_1, D_2, D_3; \ell_1)$-Splitting from hole $r$, for $t_r = 1, s_r \ge 1, s_1 = 0, t_1 \ge 3$ odd).**
   *Precondition:* $r$ is a hole; $\ell_1$ is a filled leaf at $r$; $c_1$ is the unique non-leaf neighbor of $r$; $D_1, D_2, D_3, \dots, D_{t_1}$ are full nontrivial components of $C_1 - c_1$, with $d_3' \in N_{D_3}(d_3)$.
   *Moves:*
   1. $d_1 \to c_1 \to r$, then $\ell_1 \to r \to c_1$, then $d_2 \to c_1 \to r$. ($c_1$ is a hole; $r$ is filled; $\ell_1$ is a hole; $D_1$ has hole $d_1$; $D_2$ has hole $d_2$.)
   2. Pair any remaining $(D_4, D_5), \dots, (D_{t_1-1}, D_{t_1})$ at $c_1$ via G1. ($c_1$ stays a hole; $r$ stays filled.)
   3. $d_3' \to d_3 \to c_1$, then $c_1 \to r \to \ell_1$.
   *Effect:* **Both $r$ and $c_1$ are holes**; $\ell_1$ is refilled (isolated, as are $\ell_2, \dots, \ell_{s_r}$); $D_1$ has hole $d_1$; $D_2$ has hole $d_2$; $D_3$ has **two adjacent holes $\{d_3, d_3'\}$**; $D_4, \dots, D_{t_1}$ each have a single hole.

9. **Gadget G9 (Depth-3 Moves for $t_r = 1, s_r \ge 1, s_1 = 0, t_1 = 1, s_2 = 0, t_2 \ge 1$ odd).**
   *Precondition:* $r$ is a hole with leaves $\ell_1, \dots, \ell_s$ ($s \ge 1$), unique non-leaf neighbor $c_1$ (degree $2$), $d_1$ is the other neighbor of $c_1$, and $D_1 - d_1$ consists of full nontrivial components $E_1, \dots, E_{t_2}$ ($t_2$ odd), with $e_1' \in N_{E_1}(e_1)$.
   *Common prefix:* $d_1 \to c_1 \to r$, then $\ell_1 \to r \to c_1$, then $e_1' \to e_1 \to d_1$. (Now $c_1, d_1$ are filled; $r, \ell_1, e_1, e_1'$ are holes.)
   - **Option A** (if $s = 1$): $d_1 \to c_1 \to r$. Now $r$ is filled and isolated ($c_1, \ell_1$ are holes), $c_1, d_1$ are holes, $E_1$ has $\{e_1, e_1'\}$, and $E_2, \dots, E_{t_2}$ can be paired at $d_1$ via G1.
   - **Option A'** (if $s \ge 2$): $d_1 \to c_1 \to r$, then $\ell_2 \to r \to \ell_1$. Now $r, c_1, d_1$ are holes, $\ell_1, \ell_3, \dots, \ell_s$ ($s - 1$ leaves) are isolated, $E_1$ has $\{e_1, e_1'\}$, and $E_2, \dots, E_{t_2}$ can be paired at $d_1$ via G1.
   - **Option B** (any $s \ge 1$): $c_1 \to d_1 \to e_1$. Now $r, c_1, d_1$ are holes, $\ell_2, \dots, \ell_s$ ($s - 1$ leaves) are isolated, $E_1$ has a single hole at $e_1'$ (since $e_1$ is filled), and $E_2, \dots, E_{t_2}$ can be paired at $d_1$ via G1.

---

## 3. Main Theorem and Simultaneous Induction

**Theorem.** For every tree $T$ with $n = |V(T)| \ge 2$:
- $(P_1)$ For every edge $uv \in E(T)$, $\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v) \ge \alpha(T)$.
- $(P_2)$ For every vertex $r \in V(T)$, there exists $w \in N_T(r)$ such that $\mathrm{Fs}(T, r) + \mathrm{Fs}(T, w) \ge \alpha(T) + 1$.
- $(P_3)$ For every vertex $r \in V(T)$, $2\,\mathrm{Fs}(T, r) \ge \alpha(T) - 1$.
- $(\diamond_2)$ For every edge $uv \in E(T)$, $2\,\mathrm{Fs}(T, \{u, v\}) \ge \alpha(T) - 1$.
- $(\diamond_3)$ For every ordered edge $(u, v)$ with $uv \in E(T)$, $\mathrm{Fs}(T, v) + \mathrm{Fs}(T, \{u, v\}) \ge \alpha(T)$.

### Proof

We proceed by strong induction on $n = |V(T)| \ge 2$.

**Base cases ($n = 2, 3$).**
- $n = 2$ ($K_2$, edge $01$): $\alpha = 1$, $\mathrm{Fs}(0) = \mathrm{Fs}(1) = 1$, $\mathrm{Fs}(\{0,1\}) = 0$. Then $(P_1)$: $1+1 \ge 1$; $(P_2)$: $1+1 \ge 2$; $(P_3)$: $2 \ge 0$; $(\diamond_2)$: $0 \ge 0$; $(\diamond_3)$: $1+0 \ge 1$.
- $n = 3$ ($P_3 = 0\text{-}1\text{-}2$): $\alpha = 2$, $\mathrm{Fs}(0)=\mathrm{Fs}(2)=1$, $\mathrm{Fs}(1)=2$, $\mathrm{Fs}(\{0,1\})=\mathrm{Fs}(\{1,2\})=1$. All five claims hold ($1+2=3 \ge 3$, $2 \ge 1$, $4 \ge 1$, $2 \ge 1$, $1+1=2 \ge 2$, $2+1=3 \ge 2$).

Now let $n \ge 4$, and assume $(P_1), (P_2), (P_3), (\diamond_2), (\diamond_3)$ hold for all trees on $2 \le n' < n$ vertices. Note that when applying $(P_2)$ to a smaller nontrivial component $C$ at attachment vertex $c \in V(C)$, we may always choose $c' \in N_C(c)$ so that $\mathrm{Fs}(C, c) + \mathrm{Fs}(C, c') \ge \alpha(C) + 1$. Similarly, when applying G1 to two components $(C_1, C_2)$ at a hole $r$, averaging the two orientations $(c_1', c_2)$ and $(c_1, c_2')$ contributes $\alpha(C_1) + 1 + \alpha(C_2) + 1$ to $2\,\mathrm{Fs}$.

We prove the five claims for $T$ in strict non-circular order: first $(\diamond_2)$, then $(P_3)$, then $(\diamond_3)$, and finally $(P_1)$ and $(P_2)$.

---

### Part 1: Proof of $(\diamond_2)$ ($2\,\mathrm{Fs}(T, \{u, v\}) \ge \alpha(T) - 1$)

Start with holes $\{u, v\}$ on edge $uv \in E(T)$. Since $u$ and $v$ are holes, all $s_u + s_v$ leaves at $u, v$ are isolated unless moved, and $T_u - u$ and $T_v - v$ are decoupled.

1. **$(t_u, t_v) = (\text{even}, \text{even})$:**
   Pair $A_1, \dots, A_{t_u}$ at $u$ and $B_1, \dots, B_{t_v}$ at $v$ via G1 (using $(P_2)$ on each component). Averaging the two complementary orientations gives
   $$2\,\mathrm{Fs}(T, \{u, v\}) \ge 2(s_u + s_v) + \sum_{i=1}^{t_u}(\alpha(A_i)+1) + \sum_{j=1}^{t_v}(\alpha(B_j)+1) \ge \alpha(T) - 1 + s_u + s_v + t_u + t_v \ge \alpha(T) - 1.$$

2. **$(t_u, t_v) = (\text{even}, \text{odd})$** ($t_u$ even, $t_v \ge 1$ odd; the case $(\text{odd}, \text{even})$ is symmetric):
   Pair $A_1, \dots, A_{t_u}$ at $u$ via G1.
   - *If $t_v \ge 3$:* Apply G7 to $(B_1, B_2, B_3)$ at $v$ (also pairing $B_4, \dots, B_{t_v}$ at $v$). Averaging with swapping $B_2 \leftrightarrow B_3$ and using $(P_2)$ on $B_2, \dots, B_{t_v}$ and $(\diamond_2)$ on $B_1$ yields
     $$2\,\mathrm{Fs}(T, \{u, v\}) \ge 2(s_u + s_v) + \sum_{i=1}^{t_u}(\alpha(A_i)+1) + (\alpha(B_1)-1) + \sum_{j=2}^{t_v}(\alpha(B_j)+1) \ge \alpha(T) + s_u + s_v + t_u + t_v - 3 \ge \alpha(T).$$
   - *If $t_v = 1$ and $s_v = 0$:* Here $v$ has degree $2$ with neighbors $u$ (hole) and $b_1 \in V(B_1)$ (filled). Pair $A_1, \dots, A_{t_u}$ at $u$ via G1 (leaving $u$ a hole outside $A_1, \dots, A_{t_u}$ and $B_1$, and keeping all $s_u$ leaves isolated). Let $B_1 - b_1$ have $s_1 \ge 0$ leaves $y_1, \dots, y_{s_1}$ and $t_1 \ge 0$ nontrivial components $D_1, \dots, D_{t_1}$ with $d_k \in N_T(b_1) \cap V(D_k)$ ($s_1 + t_1 \ge 1$). Note that for any MIS $I$ of $T$, $|I| \le s_u + \sum_{i=1}^{t_u}\alpha(A_i) + \alpha(T_v) \le s_u + s_1 + 1 + \sum\alpha(A_i) + \sum\alpha(D_k)$ if $u \notin I$, and $|I| \le 1 + \sum\alpha(A_i) + \alpha(B_1) \le s_u + s_1 + 2 + \sum\alpha(A_i) + \sum\alpha(D_k)$ if $u \in I$, so in all cases $\alpha(T) \le s_u + s_1 + 2 + \sum_{i=1}^{t_u}\alpha(A_i) + \sum_{k=1}^{t_1}\alpha(D_k)$.
     - *If $t_1 = 0$ ($s_1 \ge 1$):* Jump $y_1 \to b_1 \to v$. Then $b_1$ and $y_1$ are holes (with no further moves played in $B_1$), so $v$ (adjacent only to holes $u, b_1$) and $y_2, \dots, y_{s_1}$ (adjacent only to hole $b_1$) are isolated, giving $s_1$ pegs on $T_v$. Since $u \notin I \implies |I| \le s_u + \sum\alpha(A_i) + (s_1 + 1)$ and $u \in I \implies |I| \le 1 + \sum\alpha(A_i) + s_1 \le s_u + \sum\alpha(A_i) + s_1 + 1$, we have $\alpha(T) \le s_u + s_1 + 1 + \sum_{i=1}^{t_u}\alpha(A_i)$, and thus
       $$2\,\mathrm{Fs}(T, \{u, v\}) \ge 2(s_u + s_1) + \sum_{i=1}^{t_u}(\alpha(A_i)+1) \ge \alpha(T) + s_u + s_1 + t_u - 1 \ge \alpha(T).$$
     - *If $t_1 \ge 2$ is even:* Apply G6 to $(v, b_1; D_1, D_2)$ and pair $D_3, \dots, D_{t_1}$ at $b_1$ via G1. Then $v$ and $b_1$ both end as holes outside $D_1, \dots, D_{t_1}$, keeping all $s_1$ leaves isolated. Using $(P_2)$ on all $A_i, D_k$:
       $$2\,\mathrm{Fs}(T, \{u, v\}) \ge 2(s_u + s_1) + \sum_{i=1}^{t_u}(\alpha(A_i)+1) + \sum_{k=1}^{t_1}(\alpha(D_k)+1) \ge \alpha(T) + s_u + s_1 + t_u + t_1 - 2 \ge \alpha(T).$$
     - *If $t_1 \ge 1$ is odd:* Jump $d_1 \to b_1 \to v$ and pair $D_2, \dots, D_{t_1}$ at $b_1$ via G1. Then $u$ and $b_1$ both end as holes outside $A_1, \dots, A_{t_u}, D_1, \dots, D_{t_1}$, so $v$ (adjacent only to holes $u, b_1$) and all $s_u + s_1$ leaves at $u, b_1$ stay isolated, while $D_1$ has hole $d_1$. Using $(P_3)$ on $D_1$ and $(P_2)$ on $A_1, \dots, A_{t_u}, D_2, \dots, D_{t_1}$:
       $$2\,\mathrm{Fs}(T, \{u, v\}) \ge 2(s_u + 1 + s_1) + \sum_{i=1}^{t_u}(\alpha(A_i)+1) + (\alpha(D_1)-1) + \sum_{k=2}^{t_1}(\alpha(D_k)+1) \ge \alpha(T) + s_u + s_1 + t_u + t_1 - 2 \ge \alpha(T) - 1.$$
   - *If $t_v = 1$ and $s_v \ge 1$:*
     - If $s_u = 0, t_u = 0, s_v = 2$: Jump $b_1' \to b_1 \to v$ then $\ell_v^{(1)} \to v \to u$, filling $u$ ($+1$, isolated) while leaving $\ell_v^{(2)}$ isolated ($+1$) and $\{b_1, b_1'\}$ in $B_1$. By $(\diamond_2)$ on $B_1$, $2\,\mathrm{Fs}(T, \{u, v\}) \ge 4 + (\alpha(B_1) - 1) = 3 + \alpha(B_1) = \alpha(T)$.
    - If $s_u = 0, t_u = 0, s_v \ge 3$ OR $s_u + t_u \ge 1$: Pair $(B_1, \ell_v)$ at $v$ via G1, giving $2\,\mathrm{Fs}(T, \{u, v\}) \ge 2(s_u + s_v - 1) + \sum_{i=1}^{t_u}(\alpha(A_i)+1) + (\alpha(B_1)-1)$.
      - If $s_u = t_u = 0, s_v \ge 3$: $\alpha(T) = 1 + s_v + \alpha(B_1)$, so excess $\ge s_v - 4 \ge -1$.
      - If $s_u = 0, t_u \ge 2, s_v \ge 1$: $\alpha(T) \le 1 + s_v + \sum \alpha(A_i) + \alpha(B_1)$, so excess $\ge s_v + t_u - 4 \ge -1$.
      - If $s_u \ge 1, s_v \ge 1$: $\alpha(T) = s_u + s_v + \sum \alpha(A_i) + \alpha(B_1)$, so excess $\ge s_u + s_v + t_u - 3 \ge -1$.
     - If $s_u = t_u = 0, s_v = 1$: Jump $b_1' \to b_1 \to v$ then $\ell_v \to v \to u$. Then $u$ is isolated ($+1$), $v$ and $\ell_v$ are holes, and $B_1$ has holes $\{b_1, b_1'\}$, giving $2\,\mathrm{Fs}(T, \{u, v\}) \ge 2 + (\alpha(B_1)-1) = \alpha(B_1) + 1 \ge \alpha(T) - 1$.

3. **$(t_u, t_v) = (\text{odd}, \text{odd})$:**
   - *If $t_u \ge 3$ and $t_v \ge 3$:* Apply G7 on both sides (averaging $A_2 \leftrightarrow A_3$ and $B_2 \leftrightarrow B_3$):
     $$2\,\mathrm{Fs}(T, \{u, v\}) \ge 2(s_u + s_v) + \sum_{i=1}^{t_u}\alpha(A_i) + \sum_{j=1}^{t_v}\alpha(B_j) + (t_u - 2) + (t_v - 2) \ge \alpha(T) - 1 + s_u + s_v + t_u + t_v - 4 \ge \alpha(T) + 1.$$
   - *If $t_u \ge 1$ odd, $t_v = 1$* (symmetric to $t_u = 1, t_v \ge 3$ odd; all $s_u, s_v \ge 0$):
     First pair $A_2, \dots, A_{t_u}$ at hole $u$ via G1 (vacuous if $t_u = 1$; $u, v$ stay holes and $A_1, B_1$ remain full). Next jump $a_1' \to a_1 \to u$ and $b_1' \to b_1 \to v$ (disjoint, filling $u, v$ and creating holes $a_1, a_1', b_1, b_1'$), and compare two continuations:
     - *(i)* Jump $u \to v \to b_1$. Both $u$ and $v$ return to being holes (outside $A_1, \dots, A_{t_u}, B_1$), keeping all $s_u + s_v$ leaves isolated; $A_1$ has holes $\{a_1, a_1'\}$, $B_1$ has hole $b_1'$.
     - *(ii)* Jump $v \to u \to a_1$ (using the complementary G1 orientation on $A_2, \dots, A_{t_u}$). Again both $u$ and $v$ end as holes, keeping all $s_u + s_v$ leaves isolated; $A_1$ has hole $a_1'$, $B_1$ has holes $\{b_1, b_1'\}$.
     Adding (i) and (ii), and applying $(\diamond_3)$ to $A_1$ (ordered edge $(a_1, a_1')$), $(\diamond_3)$ to $B_1$ (ordered edge $(b_1, b_1')$), and $(P_2)$ to $A_2, \dots, A_{t_u}$, gives:
     $$2\,\mathrm{Fs}(T, \{u, v\}) \ge 2(s_u + s_v) + \big(\mathrm{Fs}(A_1, \{a_1, a_1'\}) + \mathrm{Fs}(A_1, a_1')\big) + \big(\mathrm{Fs}(B_1, b_1') + \mathrm{Fs}(B_1, \{b_1, b_1'\})\big) + \sum_{i=2}^{t_u}(\alpha(A_i)+1)$$
     $$\ge 2(s_u + s_v) + \sum_{i=1}^{t_u}\alpha(A_i) + \alpha(B_1) + (t_u - 1) \ge \alpha(T) - 1 + s_u + s_v + t_u - 1 \ge \alpha(T) - 1.$$

This completes the proof of $(\diamond_2)$ for $T$.

---

### Part 2: Proof of $(P_3)$ ($2\,\mathrm{Fs}(T, r) \ge \alpha(T) - 1$)

Let $r \in V(T)$, with $s$ leaves and $t$ nontrivial components $C_1, \dots, C_t$ in $T - r$.
1. **$t$ even:** If $t = 0$, $T = K_{1, s}$ ($s \ge 1$), so $\mathrm{Fs}(T, r) = s = \alpha(T)$ and $2s \ge s - 1$. If $t \ge 2$ is even, pairing all $C_i$ at $r$ via G1 and applying $(P_2)$ gives $2\,\mathrm{Fs}(T, r) \ge 2s + \sum_{i=1}^t(\alpha(C_i)+1) \ge \alpha(T) - 1 + s + t \ge \alpha(T) + 1$.
2. **$t = 1, s = 0$ ($r$ is a leaf):** Let $c_1$ be the unique neighbor of $r$ in $C_1 = T - r$, and decompose $C_1 - c_1$ into $s_1 \ge 0$ leaves $y_1, \dots, y_{s_1}$ and $t_1 \ge 0$ nontrivial components $D_1, \dots, D_{t_1}$ with $d_j \in N_T(c_1) \cap V(D_j)$. Note $\alpha(T) \le s_1 + 1 + \sum_{j=1}^{t_1}\alpha(D_j)$ (if $r \in I$ then $c_1 \notin I$; if $r \notin I$ then $|I| \le \alpha(C_1) \le s_1 + 1 + \sum_{j=1}^{t_1}\alpha(D_j)$).
   - *If $t_1 = 0$ ($s_1 \ge 2$ since $n \ge 4$):* Jump $y_1 \to c_1 \to r$. Since $c_1$ and $y_1$ are holes and no further moves are made, $r$ and $y_2, \dots, y_{s_1}$ stay isolated, giving $2\,\mathrm{Fs}(T, r) \ge 2s_1 \ge s_1 + 2 > s_1 + 1 = \alpha(T)$.
   - *If $t_1 \ge 2$ is even:* Apply G6 to $(r, c_1; D_1, D_2)$ and pair $D_3, \dots, D_{t_1}$ at $c_1$ via G1. Both $r$ and $c_1$ end as holes outside $D_1, \dots, D_{t_1}$, keeping all $s_1$ leaves isolated. By $(P_2)$ on $D_1, \dots, D_{t_1}$:
     $$2\,\mathrm{Fs}(T, r) \ge 2s_1 + \sum_{j=1}^{t_1}(\alpha(D_j)+1) \ge \alpha(T) + s_1 + t_1 - 1 \ge \alpha(T) + 1.$$
   - *If $t_1 \ge 1$ is odd:* Jump $d_1 \to c_1 \to r$ and pair $D_2, \dots, D_{t_1}$ at $c_1$ via G1. Then $c_1$ ends as a hole outside $D_1, \dots, D_{t_1}$, so $r$ (whose only neighbor is $c_1$) and all $s_1$ leaves at $c_1$ remain isolated, while $D_1$ has hole $d_1$. By $(P_3)$ on $D_1$ and $(P_2)$ on $D_2, \dots, D_{t_1}$:
     $$2\,\mathrm{Fs}(T, r) \ge 2(1 + s_1) + (\alpha(D_1)-1) + \sum_{j=2}^{t_1}(\alpha(D_j)+1) = 2s_1 + \sum_{j=1}^{t_1}\alpha(D_j) + t_1 \ge \alpha(T) + s_1 + t_1 - 1 \ge \alpha(T).$$
   In all subcases, $2\,\mathrm{Fs}(T, r) \ge \alpha(T)$ (hence $\ge \alpha(T) - 1$).
3. **$t \ge 3$ odd ($s \ge 0$):** Apply G7 to $(C_1, C_2, C_3)$ (pairing $C_4, \dots, C_t$ at $r$), and average with swapping $C_2 \leftrightarrow C_3$. By $(\diamond_2)$ on $C_1$ and $(P_2)$ on $C_2, \dots, C_t$:
   $$2\,\mathrm{Fs}(T, r) \ge 2s + (\alpha(C_1)-1) + \sum_{i=2}^t(\alpha(C_i)+1) \ge \alpha(T) + s + t - 3 \ge \alpha(T).$$
4. **$t = 1, s \ge 1$:** Let $C_1 - c_1$ have $s_1$ leaves and $t_1$ nontrivial components $D_1, \dots, D_{t_1}$. Note $\alpha(T) = s + \alpha(C_1)$ if $r \notin I$ (and we may assume $r \notin I$ since $s \ge 1$).
   - *If $t_1 = 0$ (double star $S_{s, s_1}$, $s_1 \ge 1$):*
     If $s_1 = 1$, jumping $y_1 \to c_1 \to r$ and $\ell_1 \to r \to c_1$ leaves $c_1$ and $s - 1$ leaves at $r$, giving $\mathrm{Fs} \ge s$, so $2s \ge s + 1 = \alpha(T)$ ($s \ge 1$).
     If $s_1 \ge 2$, jumping $y_1 \to c_1 \to r$, $\ell_1 \to r \to c_1$, $y_2 \to c_1 \to y_1$ leaves $r, c_1$ as holes and $(s-1) + (s_1-1)$ leaves, so $\mathrm{Fs} \ge s + s_1 - 2 = \alpha(T) - 2$. Since $\alpha(T) = s + s_1 \ge 3$, $2(\alpha(T) - 2) = \alpha(T) + (\alpha(T) - 4) \ge \alpha(T) - 1$.
   - *If $t_1 \ge 2$ is even:* Apply G2 to $(D_1, D_2)$ from hole $r$ across $r c_1$, then pair $D_3, \dots, D_{t_1}$ at $c_1$ via G1. Both $r$ and $c_1$ end as holes, keeping all $s + s_1$ leaves: $2\,\mathrm{Fs}(T, r) \ge 2(s + s_1) + \sum_{j=1}^{t_1}(\alpha(D_j)+1) \ge \alpha(T) + s + t_1 - 1 \ge \alpha(T) + 2$.
   - *If $t_1 \ge 1$ is odd and $s_1 \ge 1$:* Let $y_1$ be a leaf at $c_1$. Jump $y_1 \to c_1 \to r$, $\ell_1 \to r \to c_1$, $d_1 \to c_1 \to y_1$, and pair $D_2, \dots, D_{t_1}$ at $c_1$ via G1. Then $r, c_1$ are holes, $s - 1 + s_1$ leaves stay pegs, $D_1$ gets hole $d_1$. By $(P_3)$ on $D_1$ and $(P_2)$ on $D_2, \dots, D_{t_1}$:
     $$2\,\mathrm{Fs}(T, r) \ge 2(s - 1 + s_1) + (\alpha(D_1)-1) + \sum_{j=2}^{t_1}(\alpha(D_j)+1) = \alpha(T) + s + s_1 + t_1 - 4 \ge \alpha(T) - 1.$$
   - *If $t_1 \ge 3$ is odd and $s_1 = 0$:* Apply G8 to $(D_1, D_2, D_3; \ell_1)$ (pairing $D_4, \dots, D_{t_1}$ at $c_1$), and average with swapping $D_2 \leftrightarrow D_3$. By $(P_3)$ on $D_1$, $(\diamond_3)$ on $D_2$ and $D_3$, and $(P_2)$ on $D_4, \dots, D_{t_1}$:
     $$2\,\mathrm{Fs}(T, r) \ge 2s + (\alpha(D_1)-1) + \alpha(D_2) + \alpha(D_3) + \sum_{j=4}^{t_1}(\alpha(D_j)+1) \ge \alpha(T) - 1 + s + t_1 - 4 \ge \alpha(T) - 1.$$
   - *If $t_1 = 1$ and $s_1 = 0$:* Here $c_1$ has degree $2$ ($r\text{-}c_1\text{-}d_1$). Let $D_1 - d_1$ have $s_2$ leaves and $t_2$ nontrivial components $E_1, \dots, E_{t_2}$. Note $\alpha(T) \le s + 1 + s_2 + \sum_{k=1}^{t_2}\alpha(E_k)$ (if $s_2 \ge 1$, replacing $d_1$ by a leaf at $d_1$ allows $c_1 \in I$, giving equality $\alpha(T) = s + 1 + s_2 + \sum_{k=1}^{t_2}\alpha(E_k)$).
     - *If $t_2$ is even:* Jump $d_1 \to c_1 \to r$, then $\ell_1 \to r \to c_1$, and pair $E_1, \dots, E_{t_2}$ at $d_1$ via G1 ($d_1$ stays a hole, so $c_1$ stays filled and isolated $+1$, and $s_2$ leaves at $d_1$ stay pegs). Then $2\,\mathrm{Fs}(T, r) \ge 2(s - 1 + 1 + s_2) + \sum_{k=1}^{t_2}(\alpha(E_k)+1) \ge \alpha(T) + s + s_2 + t_2 - 1 \ge \alpha(T)$.
     - *If $t_2 \ge 1$ is odd and $s_2 \ge 1$:* Jump $d_1 \to c_1 \to r$, $\ell_1 \to r \to c_1$, $e_1' \to e_1 \to d_1$, then $d_1 \to c_1 \to r$; if $s \ge 2$, also jump $\ell_2 \to r \to c_1$. Then $d_1$ is a hole (isolating all $s_2$ leaves at $d_1$), $E_1$ has holes $\{e_1, e_1'\}$, and $E_2, \dots, E_{t_2}$ are paired at $d_1$ via G1. On the $r$-side, if $s = 1$ then $r$ itself is isolated ($+1$); if $s \ge 2$ then $c_1$ is isolated ($+1$) alongside $s - 2$ leaves at $r$ ($s - 1$ pegs). By $(\diamond_2)$ on $E_1$ and $(P_2)$ on $E_2, \dots, E_{t_2}$:
       - If $s = 1$: $2\,\mathrm{Fs}(T, r) \ge 2(1 + s_2) + (\alpha(E_1)-1) + \sum_{k=2}^{t_2}(\alpha(E_k)+1) = \alpha(T) + s_2 + t_2 - 2 \ge \alpha(T)$.
       - If $s \ge 2$: $2\,\mathrm{Fs}(T, r) \ge 2(s - 1 + s_2) + (\alpha(E_1)-1) + \sum_{k=2}^{t_2}(\alpha(E_k)+1) = \alpha(T) + s + s_2 + t_2 - 5 \ge \alpha(T) - 1$.
     - *If $t_2 \ge 1$ is odd and $s_2 = 0$:* Apply G9! Averaging Option A (if $s = 1$) or Option A' (if $s \ge 2$) with Option B and using $(\diamond_3)$ on $E_1$ and $(P_2)$ on $E_2, \dots, E_{t_2}$ gives:
       - If $s = 1$: $2\,\mathrm{Fs}(T, r) \ge 1 + \alpha(E_1) + \sum_{k=2}^{t_2}(\alpha(E_k)+1) \ge \alpha(T) + t_2 - 2 \ge \alpha(T) - 1$.
       - If $s \ge 2$: $2\,\mathrm{Fs}(T, r) \ge 2(s - 1) + \alpha(E_1) + \sum_{k=2}^{t_2}(\alpha(E_k)+1) \ge \alpha(T) + s + t_2 - 4 \ge \alpha(T) - 1$.

This completes the proof of $(P_3)$ for $T$.

---

### Part 3: Proof of $(\diamond_3)$ ($\mathrm{Fs}(T, v) + \mathrm{Fs}(T, \{u, v\}) \ge \alpha(T)$)

Let $(u, v)$ be an ordered edge of $T$. Note that $2(\mathrm{Fs}(T, v) + \mathrm{Fs}(T, \{u, v\}))$ is an even integer, so proving $2(\mathrm{Fs}(T, v) + \mathrm{Fs}(T, \{u, v\})) \ge 2\alpha(T) - 1$ already implies $\ge 2\alpha(T)$.

1. **$t_v$ odd:**
   - *If $|V(T_u)| \ge 2$:* Since $t_v + 1$ is even, pairing $B_1, \dots, B_{t_v}$ and $T_u$ at $v$ via G1 using $(P_2)$ gives $2\,\mathrm{Fs}(T, v) \ge 2s_v + \sum_{j=1}^{t_v}(\alpha(B_j)+1) + (\alpha(T_u)+1) \ge \alpha(T) + s_v + t_v \ge \alpha(T) + 1$. Combining with $(\diamond_2)$ ($2\,\mathrm{Fs}(T, \{u, v\}) \ge \alpha(T) - 1$) gives $2(\mathrm{Fs}(T, v) + \mathrm{Fs}(T, \{u, v\})) \ge 2\alpha(T)$.
   - *If $u$ is a leaf at $v$:* Put $X=\mathrm{Fs}(T,v)$ and $Y=\mathrm{Fs}(T,\{u,v\})$. Parts 1 and 2 give $2X,2Y\ge\alpha(T)-1$. Therefore it suffices to show $2Y\ge\alpha(T)$ or to prove the sum directly. We cannot jump over $v$ while both $u,v$ are holes.
     - If $t_v\ge3$, Part 1, Case 2 already gives $2Y\ge\alpha(T)$.
     - Let $t_v=1$, $B=B_1$, $b=b_1$ and $b'\in N_B(b)$. If $s_v\ge1$, start both plays with $b'\to b\to v$. For $X$, continue with $u\to v\to b$. For $Y$, use $\ell_v\to v\to u$ with a leaf $\ell_v\ne u$. Both leave $v$ empty and $s_v$ isolated pegs outside $B$. By $(\diamond_3)$ on $B$,
       $$X+Y\ge 2s_v+\mathrm{Fs}(B,b')+\mathrm{Fs}(B,\{b,b'\})\ge 2s_v+\alpha(B)\ge\alpha(T).$$
     - Suppose $t_v=1$ and $s_v=0$. In Part 1, Case 2, the bounds with $t_u=s_u=0$ already give $2Y\ge\alpha(T)$ unless $B-b$ consists of just one nontrivial component $C$ and no isolated vertices. In this last case write $c$ for the unique neighbor of $b$ in $C$. We have $\alpha(T)=1+\alpha(B)\le 2+\alpha(C)$. For $Y$, the jump $c\to b\to v$ isolates $v$ and leaves $C$ with hole $c$. Thus $Y\ge1+\mathrm{Fs}(C,c)$. Part 2, Cases 1–3 on the smaller tree $C$ (or direct inspection for $|C|=2,3$) gives $2\mathrm{Fs}(C,c)\ge\alpha(C)$ unless $C-c$ has $p\ge1$ leaves at $c$ and one nontrivial component $E$. Here $\alpha(C)=p+\alpha(E)$. Take $e\in N_T(c)\cap V(E)$, $e'\in N_E(e)$ and a leaf $z$ at $c$.
       - For $Y$, after $c\to b\to v$, play $e'\to e\to c$, $z\to c\to e$. There are $p$ isolated pegs outside $E$, and $e'$ is its only hole.
       - For $X$, play $c\to b\to v$, $u\to v\to b$, $e'\to e\to c$, $c\to b\to v$. There are $p+1$ isolated pegs outside $E$, and its holes are $e,e'$.

       Applying $(\diamond_3)$ to $E$ gives $X+Y\ge 2p+1+\alpha(E)\ge 2+\alpha(C)\ge\alpha(T)$.

2. **$t_v$ even, $t_u$ even:**
   - *If $t_u = t_v = 0$:* For $K_2$, $1+0=1$; for star with leaf $v$ ($s_u \ge 1, s_v = 0$), $\mathrm{Fs}(T,v)=s_u, \mathrm{Fs}(T,\{u,v\})=s_u$, sum $2s_u \ge s_u+1 = \alpha(T)$; for star with center $v$ ($s_u = 0, s_v \ge 1$), $\mathrm{Fs}(T,v)=s_v+1=\alpha(T)$; for double star ($s_u, s_v \ge 1$), $\mathrm{Fs}(T, \{u, v\}) = s_u + s_v = \alpha(T)$.
   - *If $t_v \ge 2$ and ($t_u \ge 2$ or $s_u \ge 1$):* By G2 (if $t_u \ge 2$) or G3 (if $t_u = 0, s_u \ge 1$) from hole $v$, plus G1 pairing, $2\,\mathrm{Fs}(T, v) \ge 2(s_u+s_v) + \sum (\alpha(A_i)+1) + \sum (\alpha(B_j)+1) \ge \alpha(T) + 2$. Combined with $(\diamond_2)$, sum $\ge 2\alpha(T) + 1$.
   - *If $t_v \ge 2, t_u = 0, s_u = 0$ ($u$ is a leaf at $v$):* At $v$, $u$ is a leaf, so $2\,\mathrm{Fs}(T, v) \ge 2(s_v + 1) + \sum (\alpha(B_j)+1) \ge \alpha(T) + 3$. Combined with $(\diamond_2)$, sum $\ge 2\alpha(T) + 2$.
   - *If $t_v = 0, t_u \ge 2$:*
     - If $s_v \ge 1$: By G6 on $(v, u; A_1, A_2)$ + G1 on $A_3, \dots, A_{t_u}$ at $u$ (leaving both $u, v$ holes and all $s_u + s_v$ leaves isolated), $2\,\mathrm{Fs}(T, v) \ge 2(s_u + s_v) + \sum_{i=1}^{t_u}(\alpha(A_i)+1) \ge \alpha(T) - 1 + s_u + s_v + t_u \ge \alpha(T) + 2$. Combined with $(\diamond_2)$, sum $\ge 2\alpha(T) + 1$.
     - If $s_v = 0$ ($v$ is a leaf at $u$): By G6 from hole $v$ + G1, $2\,\mathrm{Fs}(T, v) \ge 2s_u + \sum (\alpha(A_i)+1) \ge \alpha(T) - 1 + s_u + t_u \ge \alpha(T) + 1$. Combined with $(\diamond_2)$, sum $\ge 2\alpha(T)$.

3. **$t_v$ even, $t_u \ge 1$ odd:**
   - *If $t_v \ge 2$:* Apply G4 from hole $v$ (with $v$ as the even side and $u$ as the odd side), pairing remaining $B_3,\dots,B_{t_v}$ at $v$ and $A_2,\dots,A_{t_u}$ at $u$ via G1, and averaging $B_1 \leftrightarrow B_2$:
     $$2\,\mathrm{Fs}(T, v) \ge 2(s_u + s_v) + \sum_{j=1}^{t_v}(\alpha(B_j)+1) + (\alpha(A_1)-1) + \sum_{i=2}^{t_u}(\alpha(A_i)+1) \ge \alpha(T) - 1 + s_u + s_v + t_v + t_u - 2 \ge \alpha(T).$$
     Combined with $(\diamond_2)$ ($2\,\mathrm{Fs}(T, \{u, v\}) \ge \alpha(T) - 1$), sum $\ge 2\alpha(T) - 1$, hence $\ge 2\alpha(T)$.
   - *If $t_v = 0, s_v = 0$ ($v$ is a leaf at $u$):*
     - If $s_u = 0$: By Part 2, Case 2 at leaf $r = v$ ($t = 1, s = 0$), $2\,\mathrm{Fs}(T, v) \ge \alpha(T)$. Combined with $(\diamond_2)$, sum $\ge 2\alpha(T) - 1$, hence $\ge 2\alpha(T)$.
     - If $s_u \ge 1$: From hole $v$, jump $a_1 \to u \to v$ and pair $A_2, \dots, A_{t_u}$ at $u$ via G1: $2\,\mathrm{Fs}(T, v) \ge 2(1 + s_u) + (\alpha(A_1)-1) + \sum_{i=2}^{t_u}(\alpha(A_i)+1) = \alpha(T) + s_u + t_u - 1 \ge \alpha(T) + 1$. Combined with $(\diamond_2)$, sum $\ge 2\alpha(T)$.
   - *If $t_v = 0, s_v \ge 1$:*
     - If $t_u \ge 3$: From holes $\{u, v\}$, apply G7 at $u$ (averaging $A_2 \leftrightarrow A_3$): $2\,\mathrm{Fs}(T, \{u, v\}) \ge 2s_v + 2s_u + \sum_{i=1}^{t_u}\alpha(A_i) + t_u - 2 \ge \alpha(T) + s_v + s_u + t_u - 3 \ge \alpha(T) + 1$. Combined with $(P_3)$ at $v$, sum $\ge 2\alpha(T)$.
     - If $t_u = 1, s_u = 0$: Here $u$ has degree $2$ with neighbors $v$ (hole) and $a_1 \in V(A_1)$. Let $A_1 - a_1$ have $s_1 \ge 0$ leaves $x_1, \dots, x_{s_1}$ and $t_1 \ge 0$ nontrivial components $D_1, \dots, D_{t_1}$ ($d_k \in N_T(a_1) \cap V(D_k)$, $s_1 + t_1 \ge 1$). Since $s_v \ge 1$, $\alpha(T) = s_v + \alpha(T_u) \le s_v + 1 + s_1 + \sum_{k=1}^{t_1}\alpha(D_k)$. From holes $\{u, v\}$:
       - If $t_1 = 0$ ($s_1 \ge 1$): Jump $x_1 \to a_1 \to u$. With $v, a_1, x_1$ holes and no further moves, $u$, $x_2, \dots, x_{s_1}$, and all $s_v$ leaves at $v$ are isolated, giving $2\,\mathrm{Fs}(T, \{u, v\}) \ge 2(s_v + s_1) = \alpha(T) + s_v + s_1 - 1 \ge \alpha(T) + 1$ (since $\alpha(T) = s_v + 1 + s_1$).
       - If $t_1 \ge 2$ is even: Apply G6 to $(u, a_1; D_1, D_2)$ and G1 to $D_3, \dots, D_{t_1}$ at $a_1$, keeping $v, u, a_1$ as holes outside $D_1, \dots, D_{t_1}$ and all $s_v + s_1$ leaves isolated: $2\,\mathrm{Fs}(T, \{u, v\}) \ge 2(s_v + s_1) + \sum_{k=1}^{t_1}(\alpha(D_k)+1) \ge \alpha(T) + s_v + s_1 + t_1 - 1 \ge \alpha(T) + 2$.
       - If $t_1 \ge 1$ is odd: Jump $d_1 \to a_1 \to u$ and pair $D_2, \dots, D_{t_1}$ at $a_1$ via G1. Both $v$ and $a_1$ stay holes outside $D_1, \dots, D_{t_1}$, so $u$ (adjacent only to holes $v, a_1$) and all $s_v + s_1$ leaves stay isolated, while $D_1$ gets hole $d_1$: $2\,\mathrm{Fs}(T, \{u, v\}) \ge 2(s_v + 1 + s_1) + (\alpha(D_1)-1) + \sum_{k=2}^{t_1}(\alpha(D_k)+1) \ge \alpha(T) + s_v + s_1 + t_1 - 1 \ge \alpha(T) + 1$.
       In all cases $2\,\mathrm{Fs}(T, \{u, v\}) \ge \alpha(T) + 1$; combined with $(P_3)$ at $v$, sum $\ge 2\alpha(T)$.
     - If $t_u = 1, s_u \ge 1$:
       From hole $v$: jump $a_1 \to u \to v$, $\ell_v^{(1)} \to v \to u$, $\ell_u \to u \to v$, and (if $s_v \ge 2$) $\ell_v^{(2)} \to v \to \ell_v^{(1)}$.
       - If $s_v = 1$: $v$ is isolated ($+1$, since its only neighbors $u, \ell_v^{(1)}$ are holes outside $A_1$), giving $\mathrm{Fs}(T, v) \ge s_u + \mathrm{Fs}(A_1, a_1)$.
       - If $s_v \ge 2$: $\ell_v^{(1)}$ is filled and $u, v$ are holes outside $A_1$, giving $\mathrm{Fs}(T, v) \ge s_u + s_v - 2 + \mathrm{Fs}(A_1, a_1)$.
       From holes $\{u, v\}$ (for all $s_u \ge 1, s_v \ge 1$): pair $(A_1, \ell_u)$ at $u$ via G1, keeping $u, v$ holes outside $A_1$ and giving $\mathrm{Fs}(T, \{u, v\}) \ge s_v + s_u - 1 + \mathrm{Fs}(A_1, a_1')$. Adding and applying $(P_2)$ on $A_1$ gives:
       $$\mathrm{Fs}(T, v) + \mathrm{Fs}(T, \{u, v\}) \ge 2(s_u + s_v) - 3 + \mathbf{1}[s_v = 1] + (\alpha(A_1)+1) = \alpha(T) + s_u + s_v - 2 + \mathbf{1}[s_v = 1] \ge \alpha(T) + 1.$$

This completes the proof of $(\diamond_3)$ for $T$.

---

### Part 4: Proof of $(P_1)$ and $(P_2)$

Let $uv \in E(T)$. We prove $(P_1)$ on every edge $uv$ and simultaneously verify $(P_2)$ at every vertex $r \in V(T)$.

1. **Leaf edge ($|V(T_v)| = 1$, i.e., $s_v = t_v = 0$):**
   - If $t_u = 0$: $T = K_{1, s_u + 1}$ ($s_u \ge 2$ since $n \ge 4$). Here $\mathrm{Fs}(T, u) = s_u + 1 = \alpha(T)$ and $\mathrm{Fs}(T, v) = s_u \ge 2$, so $\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v) = 2s_u + 1 \ge \alpha(T) + 2$.
   - If $t_u \ge 2$ is even: From hole $u$, $v$ and $s_u$ leaves are isolated and G1 pairs $A_1, \dots, A_{t_u}$, giving $2\,\mathrm{Fs}(T, u) \ge 2(1+s_u) + \sum(\alpha(A_i)+1) = \alpha(T) + 1 + s_u + t_u$. From hole $v$, if $s_u \ge 1$ jump $\ell_u \to u \to v$ and pair $A_1, \dots, A_{t_u}$ via G1 ($2\,\mathrm{Fs}(T, v) \ge \alpha(T) - 1 + s_u + t_u$); if $s_u = 0$ apply G6 from $v$ and pair $A_3, \dots, A_{t_u}$ via G1 ($2\,\mathrm{Fs}(T, v) \ge \alpha(T) - 1 + t_u$). Adding gives $2(\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v)) \ge 2\alpha(T) + 2s_u + 2t_u \ge 2\alpha(T) + 4$, so $\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v) \ge \alpha(T) + 2$.
   - If $t_u \ge 1$ is odd: From hole $u$, pair $(A_1, v)$ and $(A_2, \dots, A_{t_u})$ via G1, giving $2\,\mathrm{Fs}(T, u) \ge 2s_u + 2\,\mathrm{Fs}(A_1, a_1') + \sum_{i=2}^{t_u}(\alpha(A_i)+1)$. From hole $v$, jump $a_1 \to u \to v$ and pair $(A_2, \dots, A_{t_u})$ at $u$ via G1, giving $2\,\mathrm{Fs}(T, v) \ge 2(1+s_u) + 2\,\mathrm{Fs}(A_1, a_1) + \sum_{i=2}^{t_u}(\alpha(A_i)+1)$. Adding and using $(P_2)$ on $A_1$ gives $\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v) \ge \alpha(T) + s_u + t_u \ge \alpha(T) + 1$.
   Thus **every leaf edge satisfies $\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v) \ge \alpha(T) + 1$**.

2. **Double star ($t_u = t_v = 0, s_u, s_v \ge 1$):**
   Here $\alpha(T) = s_u + s_v$. Assume $s_u \le s_v$.
   - If $s_u = 1$: From hole $v$, $\ell_u \to u \to v$, $y_1 \to v \to u$ isolates $u$ ($+1$) and $s_v - 1$ leaves at $v$, so $\mathrm{Fs}(T, v) \ge s_v$. From hole $u$: if $s_v = 1$ ($P_4$), $\mathrm{Fs}(T, u) = 1$, sum $= 2 = \alpha(T)$; if $s_v \ge 2$, $y_1 \to v \to u$, $\ell_u \to u \to v$, $y_2 \to v \to y_1$ leaves $s_v - 1$ leaves, so $\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v) \ge 2s_v - 1 \ge s_v + 1 = \alpha(T)$ (and $\ge \alpha(T) + 1$ for $s_v \ge 3$).
   - If $s_u \ge 2, s_v \ge 2$: Jumping $y_1 \to v \to u$, $\ell_1 \to u \to v$, $y_2 \to v \to y_1$ from hole $u$ (and symmetrically from hole $v$) gives $\mathrm{Fs}(T, u) \ge s_u + s_v - 2$ and $\mathrm{Fs}(T, v) \ge s_u + s_v - 2$, so $\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v) \ge 2(s_u + s_v) - 4 \ge \alpha(T)$ (and $\ge \alpha(T) + 1$ for $s_u + s_v \ge 5$).
   Hence $(P_1)$ holds on all double stars (with $\ge \alpha(T) + 1$ except for the central edge of $P_4, S_{2,1}, S_{2,2}$), and $(P_2)$ holds at every vertex via its incident leaf edge(s).

3. **$(t_u, t_v) = (\text{odd}, \text{odd})$:**
   At $u$, $T - u$ has $t_u + 1$ (even) nontrivial components $A_1, \dots, A_{t_u}, T_v$; at $v$, $T - v$ has $t_v + 1$ (even) nontrivial components $B_1, \dots, B_{t_v}, T_u$. Applying G1 and $(P_2)$:
   $$2\,\mathrm{Fs}(T, u) \ge 2s_u + \sum_{i=1}^{t_u}(\alpha(A_i)+1) + (\alpha(T_v)+1), \qquad 2\,\mathrm{Fs}(T, v) \ge 2s_v + \sum_{j=1}^{t_v}(\alpha(B_j)+1) + (\alpha(T_u)+1).$$
   Checking all three cases ($u, v \notin I$; $u \in I$; $v \in I$) for $\alpha(T)$ gives $2(\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v)) \ge 2\alpha(T) - 1 + t_u + t_v + 2 \ge 2\alpha(T) + 3$, so $\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v) \ge \alpha(T) + 2$.

4. **$(t_u, t_v) = (\text{even}, \text{even})$ ($t_u + t_v \ge 2$, WLOG $t_v \ge 2$; since leaf edges are handled in Case 1, $|V(T_u)|, |V(T_v)| \ge 2$):**
   Note that $|V(T_u)| \ge 2$ ensures that if $t_u = 0$ then $s_u \ge 1$. From hole $u$, apply G2 to $(B_1, B_2)$ and G1 to the remaining pairs at $u$ and $v$. From hole $v$, apply G2 to $(A_1, A_2)$ (if $t_u \ge 2$) or G3 to $(\ell_u; B_1, B_2)$ (if $t_u = 0, s_u \ge 1$) and G1 to the remaining pairs. By $(P_2)$ on all $A_i, B_j$:
   $$\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v) \ge 2(s_u + s_v) + \sum_{i=1}^{t_u}(\alpha(A_i)+1) + \sum_{j=1}^{t_v}(\alpha(B_j)+1).$$
   If $t_u = 0$ (so $s_u \ge 1$), $\alpha(T) \le 2(s_u + s_v) + \sum \alpha(B_j)$, giving $\ge \alpha(T) + t_v \ge \alpha(T) + 2$. If $t_u \ge 2$, $\alpha(T) \le 1 + s_u + s_v + \sum \alpha(A_i) + \sum \alpha(B_j)$, giving $\ge \alpha(T) + t_u + t_v - 1 \ge \alpha(T) + 3$.

5. **$(t_u, t_v) = (\text{even}, \text{odd})$ ($t_u$ even, $t_v \ge 1$ odd; since leaf edges are handled in Case 1, $|V(T_u)|, |V(T_v)| \ge 2$):**
   Since $|V(T_u)| \ge 2$, $(P_2)$ applies to $T_u$ at $u$; from hole $v$ ($t_v + 1$ even), G1 + $(P_2)$ gives
   $$2\,\mathrm{Fs}(T, v) \ge 2s_v + \sum_{j=1}^{t_v}(\alpha(B_j)+1) + (\alpha(T_u)+1).$$
   - *Subcase 5a: $t_u \ge 2$ even (any $s_u, s_v \ge 0$).*
     From hole $u$, pair $A_3, \dots, A_{t_u}$ at $u$ via G1, apply G4 to $(A_1, A_2; B_1)$, and pair $B_2, \dots, B_{t_v}$ at $v$ via G1. Averaging $A_1 \leftrightarrow A_2$ and using $(P_2)$ on $A_1,\dots,A_{t_u}, B_2,\dots,B_{t_v}$ and $(P_3)$ on $B_1$:
     $$2\,\mathrm{Fs}(T, u) \ge 2(s_u + s_v) + \sum_{i=1}^{t_u}(\alpha(A_i)+1) + (\alpha(B_1)-1) + \sum_{j=2}^{t_v}(\alpha(B_j)+1).$$
     Adding $2\,\mathrm{Fs}(T, v)$ gives
     $$2(\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v)) \ge 2s_u + 4s_v + \sum_{i=1}^{t_u}\alpha(A_i) + \alpha(T_u) + 2\sum_{j=1}^{t_v}\alpha(B_j) + t_u + 2t_v - 1.$$
     Checking each MIS case ($u, v \notin I$; $u \in I$; $v \in I$): in the tightest case ($v \in I, s_v = 0$, where $\alpha(T) \le 1 + s_u + \sum \alpha(A_i) + \sum \alpha(B_j)$ and $\alpha(T_u) \ge s_u + \sum \alpha(A_i)$), the RHS is at least $2\alpha(T) + t_u + 2t_v - 3 \ge 2\alpha(T) + 1$. Since the LHS is even, $2(\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v)) \ge 2\alpha(T) + 2$, so $\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v) \ge \alpha(T) + 1$.
   - *Subcase 5b: $t_u = 0, s_u \ge 1, s_v \ge 1$.*
     From hole $u$, apply G5 to $(\ell_v; B_1)$ and pair $B_2, \dots, B_{t_v}$ at $v$ via G1. Using $(P_3)$ on $B_1$ and $(P_2)$ on $B_2, \dots, B_{t_v}$:
     $2\,\mathrm{Fs}(T, u) \ge 2(s_u + s_v - 1) + (\alpha(B_1)-1) + \sum_{j=2}^{t_v}(\alpha(B_j)+1)$.
     Adding $2\,\mathrm{Fs}(T, v) \ge 2s_v + \sum_{j=1}^{t_v}(\alpha(B_j)+1) + s_u + 1$ and comparing with $2\alpha(T) = 2s_u + 2s_v + 2\sum \alpha(B_j)$ gives excess $s_u + 2s_v + 2t_v - 3 \ge 1 + 2 + 2 - 3 = 2$, so $\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v) \ge \alpha(T) + 1$.
   - *Subcase 5c: $t_u = 0, s_u \ge 1, s_v = 0$.*
     - By $(P_3)$ on $T$ at $u$ (proved in Part 2!), $2\,\mathrm{Fs}(T, u) \ge \alpha(T) - 1$. Meanwhile, $2\,\mathrm{Fs}(T, v) \ge \sum_{j=1}^{t_v}(\alpha(B_j)+1) + s_u + 1 \ge \alpha(T) + t_v \ge \alpha(T) + 1$. Adding gives $2(\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v)) \ge 2\alpha(T)$, so **$(P_1)$ holds: $\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v) \ge \alpha(T)$**.
     - If $t_v \ge 3$, then $2\,\mathrm{Fs}(T, v) \ge \alpha(T) + t_v \ge \alpha(T) + 3$ and $2\,\mathrm{Fs}(T, u) \ge \alpha(T) - 1$, so $\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v) \ge \alpha(T) + 1$.
     - Finally, we verify $(P_2)$ at $u$ and $v$ when $t_u = 0, s_u \ge 1, s_v = 0, t_v = 1$ (all $s_u \ge 1$):
       - At $u$: $u$ is incident to leaf edge $u \ell_u$, which achieves $\ge \alpha(T) + 1$ by Case 1.
       - At $v$: consider the edge $v b_1 \in E(T)$. On the $v$-side of $v b_1$, $T_v' - v = \{T_u = K_{1, s_u}\}$ has $s_v' = 0$ and $t_v' = 1$ (odd). On the $b_1$-side of $v b_1$, let $B_1 - b_1$ have $s_1 \ge 0$ leaves $y_1, \dots, y_{s_1}$ and $t_1 \ge 0$ nontrivial components.
         - If $t_1$ is odd: $v b_1$ is $(\text{odd}, \text{odd}) \implies \mathrm{Fs}(T, v) + \mathrm{Fs}(T, b_1) \ge \alpha(T) + 2$ by Case 3.
         - If $t_1 \ge 2$ is even: $v b_1$ is $(\text{odd}, \text{even})$ with $t_1 \ge 2 \implies \mathrm{Fs}(T, v) + \mathrm{Fs}(T, b_1) \ge \alpha(T) + 1$ by Subcase 5a.
         - If $t_1 = 0$ ($s_1 \ge 1$): $T$ is $K_{1, s_u} - v - K_{1, s_1}$ with $\alpha(T) = s_u + s_1 + 1$. From hole $b_1$, jumping $u \to v \to b_1$ and $y_1 \to b_1 \to v$ leaves holes $u, b_1, y_1$ and $s_u + 1 + (s_1 - 1) = s_u + s_1$ isolated pegs ($\ell_1, \dots, \ell_{s_u}, v, y_2, \dots, y_{s_1}$), so $\mathrm{Fs}(T, b_1) \ge s_u + s_1$. From hole $v$, jumping $\ell_1 \to u \to v$ and $b_1 \to v \to u$ gives $1 + s_1 = s_u + s_1$ isolated pegs ($u, y_1, \dots, y_{s_1}$) when $s_u = 1$; and adding $\ell_2 \to u \to v$ when $s_u \ge 2$ leaves holes $\ell_1, \ell_2, u, b_1$ and $(s_u - 2) + 1 + s_1 = s_u + s_1 - 1$ isolated pegs ($\ell_3, \dots, \ell_{s_u}, v, y_1, \dots, y_{s_1}$). Hence $\mathrm{Fs}(T, v) \ge s_u + s_1 - 1$ (and $\ge s_u + s_1 = 2$ for $s_u = s_1 = 1$, i.e., $T = P_5$). If $s_u = s_1 = 1$, $\mathrm{Fs}(P_5, v) + \mathrm{Fs}(P_5, b_1) \ge 2 + 2 = 4 = \alpha(P_5) + 1$; if $s_u + s_1 \ge 3$, $\mathrm{Fs}(T, v) + \mathrm{Fs}(T, b_1) \ge 2(s_u + s_1) - 1 \ge s_u + s_1 + 2 = \alpha(T) + 1$.

Thus **every vertex $r \in V(T)$ has a neighbor $w \in N_T(r)$ with $\mathrm{Fs}(T, r) + \mathrm{Fs}(T, w) \ge \alpha(T) + 1$**, completing the proof of $(P_1)$ and $(P_2)$, and closing the induction! $\blacksquare$

---

## 4. Corollary: `(L1)` for All Trees

**Corollary (`(L1)` for All Trees).** *Let $T$ be a tree on $n \ge 2$ vertices and $r \in V(T)$ be a vertex such that $\alpha(T) = \alpha(T - r) + 1$. Then $2\,\mathrm{Fs}(T, r) \ge \alpha(T)$, i.e., $\mathrm{Fs}(T, r) \ge \lceil \alpha(T) / 2 \rceil$.*

*Proof.* First observe that $s_r = 0$ (no leaf of $T$ is adjacent to $r$): indeed, let $I$ be a maximum independent set of $T$ ($|I| = \alpha(T)$). Since $\alpha(T - r) = \alpha(T) - 1$, $I$ cannot lie in $T - r$, so $r \in I$. If $r$ had a leaf neighbor $\ell$, then $\ell \notin I$ and $N_T(\ell) = \{r\}$, so $(I \setminus \{r\}) \cup \{\ell\}$ would be an independent set of $T - r$ of size $\alpha(T)$, contradicting $\alpha(T - r) = \alpha(T) - 1$.

Thus $s_r = 0$. For $n = 2$, $\alpha(T) = \alpha(T - r) = 1$, so the hypothesis does not arise; for $n = 3$ ($P_3$), $\alpha(T) = \alpha(T - r) + 1$ holds only when $r$ is a leaf, where $\mathrm{Fs}(P_3, r) = 1$ and $2\,\mathrm{Fs}(P_3, r) = 2 = \alpha(P_3)$. For $n \ge 4$, $s_r = 0$ implies $t_r \ge 1$, so $(T, r)$ falls into one of Cases 1, 2, or 3 of $(P_3)$ (Part 2 of the Main Theorem):
- If $t_r \ge 2$ is even (Case 1): $2\,\mathrm{Fs}(T, r) \ge \sum_{i=1}^{t_r}(\alpha(C_i)+1) \ge \alpha(T) - 1 + t_r \ge \alpha(T) + 1 \ge \alpha(T)$.
- If $t_r = 1, s_r = 0$ (Case 2): the $C_1 - c_1$ decomposition explicitly yields $2\,\mathrm{Fs}(T, r) \ge \alpha(T)$.
- If $t_r \ge 3$ is odd (Case 3): $2\,\mathrm{Fs}(T, r) \ge (\alpha(C_1)-1) + \sum_{i=2}^{t_r}(\alpha(C_i)+1) \ge \alpha(T) + t_r - 3 \ge \alpha(T)$.

In every case $2\,\mathrm{Fs}(T, r) \ge \alpha(T)$, and since $\mathrm{Fs}(T, r) \in \mathbb{Z}$, $\mathrm{Fs}(T, r) \ge \lceil \alpha(T) / 2 \rceil$. $\blacksquare$
