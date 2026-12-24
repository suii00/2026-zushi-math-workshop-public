# REGS Problem 2 for All Unicyclic Graphs, Cycle & Outerplanar 2-Connected Bounds, and Cactus Extension

**Main Theorems (100% Unconditional, Self-Contained Proofs).**
1. **Theorem 1 (REGS Problem 2 for All Unicyclic Graphs).** For every connected unicyclic graph $G$,
   $$\mathrm{Fs}(G) \ge \left\lceil \frac{\alpha(G)}{2} \right\rceil \ge \frac{\alpha(G)}{2}.$$
2. **Theorem 2 (Arbitrary Two-Hole Bound for All Trees).** For every tree $T$ on $n \ge 2$ vertices and every pair of distinct vertices $x, y \in V(T)$,
   $$2\,\mathrm{Fs}(T, \{x, y\}) \ge \alpha(T) - 1.$$
3. **Theorem 3 (`(H1)`, `(H2)`, `(H3)` for All Cycles $C_m$).** Every cycle $C_m$ ($m \ge 3$) satisfies **`(H1)`** (`RF-from-any-h-in-I`), **`(H2)`** (`L2-via-MIS`, vacuously), and **`(H3)`** ($(\star)$, $(P_3)$, $(\diamond_2)$, $(\diamond_3)$, plus $(P_2)$ for $m \neq 4$).
4. **Theorem 4 (2-Connected Bipartite Outerplanar & Hamiltonian Bipartite Graphs).** Every Hamiltonian bipartite graph $G$ on $n \ge 4$ vertices (in particular, every 2-connected bipartite outerplanar graph) satisfies **`(H1)`** with $|S| = \alpha(G) - 1$, **`(H2)`** (vacuously), and **`(H3)`** (plus $(P_2)$ for $n \ge 6$).

**Scope & Exact Boundary for Cactus Graphs.**
By Theorem 1 of [`proof_block_cut_reduction.md`](proof_block_cut_reduction.md), Theorem 3 completely verifies `(H1)` and `(H2)` on every 2-connected block ($B \cong C_m$) of every cactus graph, and since $\alpha(C_m) = \alpha(C_m - r)$, Case A never triggers (so `(L1)` is not needed during leaf-block reduction of cactus graphs). Extending REGS to **all cactus graphs** therefore reduces to lifting $(\star)$ and $(P_3)$ across smaller cactus components. Section 6 proves the explicit **5-move $(C_4, C_4)$ Macro** resolving the Bridge A cut-vertex parity obstruction (`C_4 - r - C_4`), and Section 7 summarizes exhaustive C++ verification (zero failures across all $2{,}784{,}447$ cactus graphs on $n \le 8$, all $1{,}508{,}761$ unicyclic graphs on $n \le 8$, all $26{,}232$ labeled 2-connected outerplanar graphs on $n \le 10$, and all $280{,}391$ labeled trees on $n = 3..8$).

---

## 1. Preliminaries and Inherited Audited Results

We use the notation of [`proof_edge_sum_trees.md`](proof_edge_sum_trees.md) and [`proof_block_cut_reduction.md`](proof_block_cut_reduction.md):
- $\mathrm{Fs}(G, H)$ is the maximum size of a terminal independent set reachable in Fool's Solitaire from starting holes $H \subseteq V(G)$ (pegs on $V(G) \setminus H$); by Lemma 1 of [`proof_block_cut_reduction.md`](proof_block_cut_reduction.md), on any connected graph $G$ with $|V(G)| \ge 2$ and $H \neq \emptyset$, a reachable configuration $S \subsetneq V(G)$ is terminal iff $S$ is an independent set of $G$.
- $\mathrm{Fs}(G, r) := \mathrm{Fs}(G, \{r\})$ and $\mathrm{Fs}(G) := \max_{r \in V(G)} \mathrm{Fs}(G, r)$.
- From [`proof_edge_sum_trees.md`](proof_edge_sum_trees.md) (auditing passed), every tree $T$ on $n \ge 2$ vertices satisfies:
  - **$(P_1)$ / $(\star)$:** $\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v) \ge \alpha(T)$ for all $uv \in E(T)$;
  - **$(P_2)$:** $\forall r \in V(T),\ \exists w \in N_T(r)$ with $\mathrm{Fs}(T, r) + \mathrm{Fs}(T, w) \ge \alpha(T) + 1$;
  - **$(P_3)$:** $2\,\mathrm{Fs}(T, r) \ge \alpha(T) - 1$ for all $r \in V(T)$ (note this inequality also holds trivially for $K_1$, where $\mathrm{Fs}(K_1, r) = 0$ and $\alpha(K_1) = 1$);
  - **$(\diamond_2)$:** $2\,\mathrm{Fs}(T, \{u, v\}) \ge \alpha(T) - 1$ for all $uv \in E(T)$;
  - **$(\diamond_3)$:** $\mathrm{Fs}(T, v) + \mathrm{Fs}(T, \{u, v\}) \ge \alpha(T)$ for all ordered edges $(u, v)$ with $uv \in E(T)$.
- We also use Gadgets **G1** (2-move hole-splitting at a cut-vertex $r$) and **G7** (5-move $(C_1, C_2, C_3)$-splitting at $r$ for $t_r \ge 3$ odd) from [`proof_edge_sum_trees.md`](proof_edge_sum_trees.md), §2.

---

## 2. Theorem 3: `(H1)`, `(H2)`, and `(H3)` for All Cycles $C_m$ ($m \ge 3$)

Let $C_m = (0, 1, \dots, m - 1, 0)$ be the cycle on $m \ge 3$ vertices (indices modulo $m$).

### 2.1 Verification of `(H2)`
For every $r \in V(C_m)$, $C_m - r \cong P_{m-1}$, so
$$\alpha(C_m - r) = \left\lceil \frac{m - 1}{2} \right\rceil = \left\lfloor \frac{m}{2} \right\rfloor = \alpha(C_m).$$
Thus $\alpha(C_m) = \alpha(C_m - r) + 1$ never holds, and **`(H2)` holds vacuously** for every cycle $C_m$ ($m \ge 3$).

### 2.2 Proof of `(H1)` (`RF-from-any-h-in-I`)
- **$m = 3$ ($C_3 = K_3$):** $\alpha(C_3) = 1$, covered by Lemma 2 of [`proof_block_cut_reduction.md`](proof_block_cut_reduction.md).
- **$m = 2k$ ($k \ge 2$):** Here $\alpha(C_{2k}) = k$, and $C_{2k}$ has exactly two maximum independent sets: the even vertices and the odd vertices. By rotational symmetry, take $I = \{0, 2, \dots, 2k - 2\}$ and starting hole $h = 0$.
  1. For $i = 1, 2, \dots, k - 1$ sequentially, execute $2i \to 2i - 1 \to 2i - 2$. At step $i$, $2i - 2$ is a hole while $2i - 1$ and $2i$ are untouched pegs, so each move is valid. After $k - 1$ moves, the peg set is $\{0, 2, \dots, 2k - 4, 2k - 1\}$ and the hole set is $\{1, 3, \dots, 2k - 3, 2k - 2\}$.
  2. Execute $0 \to 2k - 1 \to 2k - 2$.
  The resulting peg set is $S = \{2, 4, \dots, 2k - 2\} = I \setminus \{0\} \subseteq I$, with $|S| = k - 1 \ge \lceil k / 2 \rceil$.
- **$m = 2k + 1$ ($k \ge 2$):** Here $\alpha(C_{2k+1}) = k$. Any independent set $I$ of size $k$ on $C_{2k+1}$ has $k + 1$ vertices in $V(C_{2k+1}) \setminus I$, creating $k - 1$ gaps of size $1$ and one gap of size $2$ between consecutive elements of $I$. Relabeling along the cycle, we may assume $I = \{0, 2, \dots, 2k - 2\}$ (with $\{2k - 1, 2k\}$ forming the size-2 gap). Let $h = 2j \in I$ ($0 \le j \le k - 1$). Using the reflection $x \mapsto 2k - 2 - x \pmod{2k+1}$ (which fixes $I$ and swaps $2k - 1 \leftrightarrow 2k$), we may assume $j \le k - 1 - j$, i.e., $0 \le 2j \le k - 1$.
  - **If $j = 0$ ($h = 0$):** Execute $2i \to 2i - 1 \to 2i - 2$ for $i = 1, 2, \dots, k$. This leaves $S = \{0, 2, \dots, 2k - 2\} = I$ of size $k \ge \lceil k / 2 \rceil$.
  - **If $1 \le j \le \lfloor (k - 1)/2 \rfloor$:** Note $2j + 4 \le k + 3 \le 2k$ (since $k \ge 3$ when $j \ge 1$). Execute three phases starting from hole $2j$:
    1. *Phase 1 ($j + 1$ moves):* First $2j + 2 \to 2j + 1 \to 2j$, then for $i = j, j - 1, \dots, 1$ sequentially execute $2i - 1 \to 2i \to 2i + 1$.
       *Invariant:* After $2j + 2 \to 2j + 1 \to 2j$, $2j$ is a peg and $2j + 1, 2j + 2$ are holes; each move $2i - 1 \to 2i \to 2i + 1$ finds $2i - 1, 2i$ full and $2i + 1$ empty, leaving $2i - 1, 2i$ empty and $2i + 1$ full. At the end of Phase 1, on $\{0, \dots, 2j + 2\}$ the pegs are $\{0, 3, 5, \dots, 2j + 1\}$ and the holes are $\{1, 2, 4, 6, \dots, 2j + 2\}$, while $\{2j + 3, \dots, 2k\}$ remains full.
    2. *Phase 2 ($j + 1$ moves):* For $i = j + 2, j + 1, \dots, 2$ sequentially execute $2i \to 2i - 1 \to 2i - 2$.
       *Invariant:* At $i = j + 2$, $2j + 4$ and $2j + 3$ are full (since $2j + 4 \le 2k$) and $2j + 2$ is empty; each step fills $2i - 2$ while emptying $2i - 1$ and $2i$, enabling the next step since $2i - 3$ is full (from Phase 1) and $2i - 4$ is empty ($2j$ down to $2$). At the end of Phase 2, on $\{0, \dots, 2j + 4\}$ the pegs are $\{0, 2\}$ and $\{3, 4, \dots, 2j + 4\}$ are holes, while $\{2j + 5, \dots, 2k\}$ remains full.
    3. *Phase 3 ($k - j - 2$ moves, vacuous if $2j + 4 = 2k$):* For $i = j + 3, j + 4, \dots, k$ sequentially execute $2i \to 2i - 1 \to 2i - 2$.
    The resulting peg set is
    $$S = \{0, 2\} \cup \{2j + 4, 2j + 6, \dots, 2k - 2\} = I \setminus \{4, 6, \dots, 2j + 2\} \subseteq I,$$
    which has size $k - j \ge k - \lfloor (k - 1)/2 \rfloor = \lceil (k + 1)/2 \rceil \ge \lceil k/2 \rceil$.

### 2.3 Proof of `(H3)` (and `(P_2)` for $m \neq 4$)
By vertex-transitivity, $\mathrm{Fs}(C_m, r)$ is independent of $r$:
- $m = 3$: $\mathrm{Fs}(C_3, 0) = 1$, $\alpha(C_3) = 1$, $\mathrm{Fs}(C_3, \{0, 1\}) = 1$ (since $\{2\}$ is independent). All of $(\star), (P_2), (P_3), (\diamond_2), (\diamond_3)$ hold.
- $m = 4$: $\mathrm{Fs}(C_4, 0) = 1$ (from hole $0$: $2 \to 1 \to 0$, $0 \to 3 \to 2$ gives $\{2\}$), $\alpha(C_4) = 2$, and $\mathrm{Fs}(C_4, \{0, 1\}) = 1$ ($3 \to 2 \to 1$ gives $\{1\}$). Thus $(\star)$ ($1+1 \ge 2$), $(P_3)$ ($2 \ge 1$), $(\diamond_2)$ ($2 \ge 1$), and $(\diamond_3)$ ($1+1 \ge 2$) hold (while $(P_2)$ fails on $C_4$).
- $m = 2k$ ($k \ge 3$): Section 2.2 gives $\mathrm{Fs}(C_{2k}, 0) \ge k - 1$. Since $k \ge 3$, $2\mathrm{Fs}(C_{2k}, 0) \ge 2k - 2 \ge k + 1 = \alpha(C_{2k}) + 1$, establishing $(P_2)$ (hence $(\star)$ and $(P_3)$). From adjacent holes $\{0, 1\}$, $C_{2k} - 0 \cong P_{2k-1}$ has hole $1$, and executing $2i + 1 \to 2i \to 2i - 1$ for $i = 1, \dots, k - 1$ yields $\{1, 3, \dots, 2k - 3\}$ of size $k - 1$; thus $2\mathrm{Fs}(C_{2k}, \{0, 1\}) \ge 2k - 2 \ge k + 1 > \alpha(C_{2k}) - 1$ ($(\diamond_2)$) and $\mathrm{Fs}(C_{2k}, 1) + \mathrm{Fs}(C_{2k}, \{0, 1\}) \ge 2k - 2 \ge k = \alpha(C_{2k})$ ($(\diamond_3)$).
- $m = 2k + 1$ ($k \ge 2$): Section 2.2 ($j = 0$) gives $\mathrm{Fs}(C_{2k+1}, 0) = k = \alpha(C_{2k+1})$, so $2\mathrm{Fs}(C_{2k+1}, 0) = 2k \ge k + 1 = \alpha(C_{2k+1}) + 1$ ($k \ge 2$), establishing $(P_2)$, $(\star)$, and $(P_3)$. From adjacent holes $\{0, 1\}$, executing $2i + 1 \to 2i \to 2i - 1$ for $i = 1, \dots, k - 1$ leaves $\{1, 3, \dots, 2k - 3, 2k\}$ (note $2k$ is adjacent only to $2k - 1$ and $0$, both holes), an independent set of size $k = \alpha(C_{2k+1})$, yielding $(\diamond_2)$ and $(\diamond_3)$. $\blacksquare$

---

## 3. Theorem 2: Arbitrary Two-Hole Bound for All Trees

**Theorem 2.** *For every tree $T$ on $n \ge 2$ vertices and every pair of distinct vertices $x, y \in V(T)$,*
$$2\,\mathrm{Fs}(T, \{x, y\}) \ge \alpha(T) - 1.$$

*Proof.* We proceed by strong induction on $n \ge 2$.
- **Base cases ($n = 2, 3$):** For $n = 2$ ($K_2$), $\alpha = 1$, $\mathrm{Fs}(K_2, \{0, 1\}) = 0$, $0 \ge 0$. For $n = 3$ ($P_3 = 0\text{-}1\text{-}2$), $\alpha = 2$, $\mathrm{Fs}(P_3, \{0, 1\}) = \mathrm{Fs}(P_3, \{0, 2\}) = 1$, $2 \ge 1$.

Now let $n \ge 4$ and assume the theorem holds for all trees on $2 \le n' < n$ vertices. Let $d := \mathrm{dist}_T(x, y) \ge 1$, and let $P = (x = u_0 - u_1 - \dots - u_d = y)$ be the unique $x\text{-}y$ path in $T$.

- **Case 1 ($d = 1$, $xy \in E(T)$):** Holds immediately by $(\diamond_2)$ for trees ([`proof_edge_sum_trees.md`](proof_edge_sum_trees.md)).

- **Case 2 ($d \ge 2$, and $x$ or $y$ is a leaf of $T$):** By symmetry, assume $\deg_T(x) = 1$, with unique neighbor $u_1$. Decompose $T - u_1$ into $\{x\}$, the component $C_y$ containing $y$ (adjacent to $u_1$ via $u_2$, where $u_2 = y$ iff $d = 2$), $s_1 \ge 0$ other leaves $\ell_1, \dots, \ell_{s_1}$ at $u_1$ (distinct from $x, y$), and $t_1 \ge 0$ other nontrivial components $D_1, \dots, D_{t_1}$ ($|V(D_j)| \ge 2$, not containing $x$ or $y$), with $d_j \in N_T(u_1) \cap V(D_j)$ and $d_j' \in N_{D_j}(d_j)$. Because $x$ is a leaf at $u_1$, swapping $u_1$ for $x$ in any independent set containing $u_1$ gives the exact identity
  $$\alpha(T) = 1 + s_1 + \sum_{j=1}^{t_1} \alpha(D_j) + \alpha(C_y).$$
  - *Subcase 2a ($t_1 \ge 1$ is odd):* Execute $d_1 \to u_1 \to x$, then pair $(D_2, D_3), \dots, (D_{t_1-1}, D_{t_1})$ at $u_1$ via G1 (vacuous if $t_1 = 1$). Afterward $u_1$ remains a hole outside $D_1, \dots, D_{t_1}$ and $C_y$ (and is never touched by moves inside $D_1, \dots, D_{t_1}$ or inside $C_y$ from hole $y$), so $x$ and all $s_1$ leaves at $u_1$ stay isolated ($1 + s_1$ pegs), $D_1$ has hole $d_1$, $D_2, \dots, D_{t_1}$ each receive $d_j$ or $d_j'$ via G1, and $C_y$ has hole $y$. Applying $(P_3)$ to $D_1$ and $C_y$ (including when $C_y = \{y\}$) and $(P_2)$ to $D_2, \dots, D_{t_1}$:
    $$2\,\mathrm{Fs}(T, \{x, y\}) \ge 2(1 + s_1) + (\alpha(D_1) - 1) + \sum_{j=2}^{t_1}(\alpha(D_j) + 1) + (\alpha(C_y) - 1) = \alpha(T) + s_1 + t_1 - 2 \ge \alpha(T) - 1.$$
  - *Subcase 2b ($t_1 \ge 2$ is even):* Apply Gadget G6 of [`proof_edge_sum_trees.md`](proof_edge_sum_trees.md) to $(x, u_1; D_1, D_2)$ ($d_1 \to u_1 \to x$, $d_2' \to d_2 \to u_1$, $x \to u_1 \to d_2$), and pair $(D_3, D_4), \dots, (D_{t_1-1}, D_{t_1})$ at $u_1$ via G1 (vacuous if $t_1 = 2$). Then both $x$ and $u_1$ end as holes outside $D_1, \dots, D_{t_1}$ and $C_y$, keeping all $s_1$ leaves at $u_1$ isolated ($+s_1$), while $C_y$ has hole $y$. Averaging over swapping $D_1 \leftrightarrow D_2$ in G6 (and G1 orientations) and applying $(P_2)$ to $D_1, \dots, D_{t_1}$ and $(P_3)$ to $C_y$:
    $$2\,\mathrm{Fs}(T, \{x, y\}) \ge 2s_1 + \sum_{j=1}^{t_1}(\alpha(D_j) + 1) + (\alpha(C_y) - 1) = \alpha(T) + s_1 + t_1 - 2 \ge \alpha(T).$$
  - *Subcase 2c ($t_1 = 0, s_1 \ge 1$):* Execute $\ell_1 \to u_1 \to x$. Now $\ell_1$ and $u_1$ are holes outside $C_y$ (and moves inside $C_y$ from hole $y$ never touch $u_1$), keeping $x$ and $\ell_2, \dots, \ell_{s_1}$ isolated ($s_1$ pegs). By $(P_3)$ on $C_y$:
    $$2\,\mathrm{Fs}(T, \{x, y\}) \ge 2s_1 + (\alpha(C_y) - 1) = \alpha(T) + s_1 - 2 \ge \alpha(T) - 1.$$
  - *Subcase 2d ($t_1 = 0, s_1 = 0$):* Here $\deg_T(u_1) = 2$ with $N_T(u_1) = \{x, u_2\}$ and $\alpha(T) = 1 + \alpha(C_y)$.
    - *If $d \ge 3$ ($u_2 \neq y$):* Execute $u_2 \to u_1 \to x$. Now $u_1$ is a hole outside $C_y$ ($|V(C_y)| = n - 2 \ge 2$) and $C_y$ has starting holes $\{u_2, y\}$, keeping $x$ isolated ($+1$, since $u_1 \notin V(C_y)$). By induction on $C_y$:
      $$2\,\mathrm{Fs}(T, \{x, y\}) \ge 2(1) + 2\,\mathrm{Fs}(C_y, \{u_2, y\}) \ge 2 + (\alpha(C_y) - 1) = \alpha(T) \ge \alpha(T) - 1.$$
    - *If $d = 2$ ($u_2 = y$):* Here $N_T(u_1) = \{x, y\}$ and $|V(C_y)| = n - 2 \ge 2$. Decompose $C_y - y$ into $s_y \ge 0$ leaves $z_1, \dots, z_{s_y}$ at $y$ and $t_y \ge 0$ nontrivial components $E_1, \dots, E_{t_y}$ ($e_k \in N_T(y) \cap V(E_k)$, $e_k' \in N_{E_k}(e_k)$), with $s_y + t_y \ge 1$ and $\alpha(T) = 1 + \alpha(C_y) \le 1 + s_y + \mathbf{1}[s_y = 0] + \sum_{k=1}^{t_y}\alpha(E_k)$.
      - If $t_y \ge 2$ is even: Pair $E_1, \dots, E_{t_y}$ at hole $y$ via G1. Then $y$ remains a hole outside $E_1, \dots, E_{t_y}$, keeping $u_1$ (adjacent only to holes $x, y$) and all $s_y$ leaves at $y$ isolated ($1 + s_y$ pegs). By $(P_2)$ on $E_1, \dots, E_{t_y}$:
        $$2\,\mathrm{Fs}(T, \{x, y\}) \ge 2(1 + s_y) + \sum_{k=1}^{t_y}(\alpha(E_k) + 1) \ge \alpha(T) + 1 + s_y - \mathbf{1}[s_y = 0] + t_y \ge \alpha(T) + 2.$$
      - If $t_y \ge 1$ is odd: Execute $e_1' \to e_1 \to y$, then $y \to u_1 \to x$, and pair $(E_2, E_3), \dots, (E_{t_y-1}, E_{t_y})$ at hole $y$ via G1 (vacuous if $t_y = 1$). Afterward $u_1$ and $y$ remain holes outside $E_1, \dots, E_{t_y}$, keeping $x$ (only neighbor $u_1$) and all $s_y$ leaves at $y$ isolated ($1 + s_y$ pegs), while $E_1$ has adjacent holes $\{e_1, e_1'\}$. By $(\diamond_2)$ on $E_1$ and $(P_2)$ on $E_2, \dots, E_{t_y}$:
        $$2\,\mathrm{Fs}(T, \{x, y\}) \ge 2(1 + s_y) + (\alpha(E_1) - 1) + \sum_{k=2}^{t_y}(\alpha(E_k) + 1) \ge \alpha(T) + s_y - \mathbf{1}[s_y = 0] + t_y - 1 \ge \alpha(T) - 1.$$
      - If $t_y = 0$ ($s_y \ge 1$): Then $\alpha(T) = 1 + s_y$, and the initial peg set $\{u_1, z_1, \dots, z_{s_y}\}$ is already an independent set of size $1 + s_y = \alpha(T)$.

- **Case 3 ($d \ge 2$, and neither $x$ nor $y$ is a leaf of $T$):**
  Decompose $T - x$ into the component $C_y$ containing $y$ (adjacent to $x$ via $u_1$), $s_x \ge 0$ leaves at $x$, and $t_x \ge 0$ other nontrivial trees $A_1, \dots, A_{t_x}$ ($a_i \in N_T(x) \cap V(A_i)$, $a_i' \in N_{A_i}(a_i)$), with $s_x + t_x \ge 1$. Symmetrically decompose $T - y$ into $C_x$, $s_y \ge 0$ leaves, and $t_y \ge 0$ other nontrivial trees $B_1, \dots, B_{t_y}$ ($s_y + t_y \ge 1$). Note $\alpha(T) \le s_x + \mathbf{1}[s_x = 0] + \sum_{i=1}^{t_x}\alpha(A_i) + \alpha(C_y)$.
  - *Subcase 3a ($t_x$ is even, or symmetrically $t_y$ is even):* Keep $x$ as a hole, pair $A_1, \dots, A_{t_x}$ at $x$ via G1 (vacuous if $t_x = 0$), leave all $s_x$ leaves isolated, and play $C_y$ from single hole $y$ (which never touches hole $x$). Using $(P_2)$ on $A_1, \dots, A_{t_x}$ and $(P_3)$ on $C_y$:
    $$2\,\mathrm{Fs}(T, \{x, y\}) \ge 2s_x + \sum_{i=1}^{t_x}(\alpha(A_i) + 1) + (\alpha(C_y) - 1) \ge \alpha(T) + s_x - \mathbf{1}[s_x = 0] + t_x - 1 \ge \alpha(T)$$
    (since $s_x \ge 1$ when $t_x = 0$, and $t_x \ge 2$ otherwise).
  - *Subcase 3b ($t_x \ge 3$ is odd, or symmetrically $t_y \ge 3$ is odd):* Keep $x$ as a hole, apply G7 to $(A_1, A_2, A_3)$ and G1 to $A_4, \dots, A_{t_x}$ at $x$, and play $C_y$ from hole $y$. Using $(\diamond_2)$ on $A_1$, $(P_2)$ on $A_2, \dots, A_{t_x}$, and $(P_3)$ on $C_y$:
    $$2\,\mathrm{Fs}(T, \{x, y\}) \ge 2s_x + (\alpha(A_1) - 1) + \sum_{i=2}^{t_x}(\alpha(A_i) + 1) + (\alpha(C_y) - 1) \ge \alpha(T) + s_x - \mathbf{1}[s_x = 0] + t_x - 3 \ge \alpha(T) - 1.$$
  - *Subcase 3c ($t_x = 1$ and $t_y = 1$):* Write $T' := C_y = T - (V(A_1) \cup \{x\} \cup \{\text{leaves at } x\})$ (so $2 \le |V(T')| < n$, since $B_1$ and $y$ lie in $T'$).
    - *If $s_x \ge 1$ (or symmetrically $s_y \ge 1$):* Execute $a_1' \to a_1 \to x$, then $u_1 \to x \to a_1$. Now $x$ is a hole, all $s_x$ leaves at $x$ are isolated ($+s_x$), $A_1$ has hole $a_1'$, and $T'$ has starting holes $\{u_1, y\}$ (with $u_1 \neq y$, since $y$ is not adjacent to $x$). Because $s_x \ge 1$, $\alpha(T) \le s_x + \alpha(A_1) + \alpha(T')$. By $(P_3)$ on $A_1$ and induction on $T'$:
      $$2\,\mathrm{Fs}(T, \{x, y\}) \ge 2s_x + (\alpha(A_1) - 1) + (\alpha(T') - 1) \ge \alpha(T) + s_x - 2 \ge \alpha(T) - 1.$$
    - *If $s_x = 0$ and $s_y = 0$:* Notice $\alpha(T) \le 1 + \alpha(A_1) + \alpha(T')$.
      - If $d = 2$ and $\deg_T(u_1) = 2$ ($N_T(u_1) = \{x, y\}$): Here $T - u_1$ consists of $C_x = A_1 \cup \{x\}$ (with leaf $x$ attached to $a_1 \in V(A_1)$) and $C_y = B_1 \cup \{y\}$ (with leaf $y$ attached to $b_1 \in V(B_1)$). Let $a := \alpha(A_1)$ and $b := \alpha(B_1)$, and set $\delta_x := \alpha(C_x) - a \in \{0, 1\}$, $\delta_y := \alpha(C_y) - b \in \{0, 1\}$, so $\alpha(T) = \max(a + b + \delta_x + \delta_y,\, a + b + 1)$. Compare two valid move options (keeping $u_1$ as a hole outside $A_1, B_1, C_x, C_y$):
        - **Choice 1:** Execute $a_1' \to a_1 \to x$, then $u_1 \to x \to a_1$ (for any $a_1' \in N_{A_1}(a_1)$), leaving $x, u_1$ as holes, $A_1$ with hole $a_1'$, and $C_y$ with hole $y$, so $\mathrm{Fs}(T, \{x, y\}) \ge \mathrm{Fs}(A_1, a_1') + \mathrm{Fs}(C_y, y)$.
        - **Choice 2:** Execute $b_1' \to b_1 \to y$, then $u_1 \to y \to b_1$ (for any $b_1' \in N_{B_1}(b_1)$), leaving $y, u_1$ as holes, $C_x$ with hole $x$, and $B_1$ with hole $b_1'$, so $\mathrm{Fs}(T, \{x, y\}) \ge \mathrm{Fs}(C_x, x) + \mathrm{Fs}(B_1, b_1')$.

        Since $x$ is a leaf of $C_x$ ($s = 0, t = 1$ in $C_x - x$), Part 2, Case 2 of [`proof_edge_sum_trees.md`](proof_edge_sum_trees.md) (and $P_3$ when $|V(C_x)| = 3$) gives $2\,\mathrm{Fs}(C_x, x) \ge \alpha(C_x)$, and symmetrically $2\,\mathrm{Fs}(C_y, y) \ge \alpha(C_y)$ (which upgrade by parity to $\alpha(C_x) + 1$ and $\alpha(C_y) + 1$ whenever $\alpha(C_x)$ or $\alpha(C_y)$ is odd). Meanwhile $(P_3)$ gives $2\,\mathrm{Fs}(A_1, a_1') \ge a - 1$ (upgrading to $a$ if $a$ is even) and $2\,\mathrm{Fs}(B_1, b_1') \ge b - 1$ (upgrading to $b$ if $b$ is even).
        - If $(\delta_x, \delta_y) = (1, 0)$, Choice 2 gives $2\,\mathrm{Fs}(T, \{x, y\}) \ge (a + 1) + (b - 1) = a + b = \alpha(T) - 1$; symmetrically, if $(\delta_x, \delta_y) = (0, 1)$, Choice 1 gives $2\,\mathrm{Fs}(T, \{x, y\}) \ge (a - 1) + (b + 1) = a + b = \alpha(T) - 1$.
        - If $(\delta_x, \delta_y) = (0, 0)$ ($\alpha(T) = a + b + 1$): if $a$ is even, Choice 1 gives $2\,\mathrm{Fs} \ge a + (b + \mathbf{1}[b \text{ odd}]) \ge a + b = \alpha(T) - 1$; if $a$ is odd, $\alpha(C_x) = a$ is odd so $2\,\mathrm{Fs}(C_x, x) \ge a + 1$, and Choice 2 gives $2\,\mathrm{Fs} \ge (a + 1) + (b - 1) = a + b = \alpha(T) - 1$.
        - If $(\delta_x, \delta_y) = (1, 1)$ ($\alpha(T) = a + b + 2$): if $a$ is even, Choice 1 gives $2\,\mathrm{Fs} \ge a + (b + 1 + \mathbf{1}[b \text{ even}]) \ge a + b + 1 = \alpha(T) - 1$; symmetrically if $b$ is even, Choice 2 gives $\ge \alpha(T) - 1$.
        - **Remaining `(1, 1)` odd-odd subcase** ($\delta_x = \delta_y = 1$, $a$ and $b$ both odd): Here $\alpha(T) = a + b + 2$ is even. If $A_1 \cong K_2$ ($a = 1$), then $\mathrm{Fs}(A_1, a_1') = 1 = (a + 1)/2$, so Choice 1 gives $2\,\mathrm{Fs}(T, \{x, y\}) \ge (a + 1) + (b + 1) = \alpha(T)$. Otherwise $|V(A_1)| \ge 3$ (so $a \ge 3$ is odd), and we prove directly that $2\,\mathrm{Fs}(C_x, x) \ge a + 3$, whence Choice 2 yields $2\,\mathrm{Fs}(T, \{x, y\}) \ge (a + 3) + (b - 1) = \alpha(T)$:
          Since $\alpha(C_x) = a + 1$, every MIS of $C_x$ contains $x$ and avoids $a_1$, so $\alpha(A_1 - a_1) = a$. Decompose $A_1 - a_1$ into $s_1 \ge 0$ leaves $\ell_1, \dots, \ell_{s_1}$ at $a_1$ and $t_1 \ge 0$ nontrivial components $D_1, \dots, D_{t_1}$ ($d_i \in N_{A_1}(a_1) \cap V(D_i)$), so $a = s_1 + \sum_{i=1}^{t_1}\alpha(D_i)$. Playing inside $C_x$ from hole $x$:
          - *If $t_1 \ge 2$ is even:* G6 on $(x, a_1; D_1, D_2)$ + G1 on $D_3, \dots, D_{t_1}$ leaves $x, a_1$ holes, $s_1$ leaves isolated, and $(P_2)$ on all $D_i$, giving $2\,\mathrm{Fs}(C_x, x) \ge 2s_1 + \sum_{i=1}^{t_1}(\alpha(D_i) + 1) = a + s_1 + t_1 \ge a + 2$, and parity ($a$ odd) upgrades this to $\ge a + 3$.
          - *If $t_1 \ge 1$ is odd and $s_1 + t_1 \ge 2$:* Jumping $d_1 \to a_1 \to x$ + G1 on $D_2, \dots, D_{t_1}$ leaves $a_1$ a hole outside $D_1, \dots, D_{t_1}$, isolating $x$ and all $s_1$ leaves, with $(P_3)$ on $D_1$ and $(P_2)$ on $D_2, \dots, D_{t_1}$, giving $2\,\mathrm{Fs}(C_x, x) \ge 2(1 + s_1) + (\alpha(D_1) - 1) + \sum_{i=2}^{t_1}(\alpha(D_i) + 1) = a + s_1 + t_1 \ge a + 2$, and parity upgrades this to $\ge a + 3$.
          - *If $t_1 = 0$ ($s_1 = a \ge 3$):* Jumping $\ell_1 \to a_1 \to x$ leaves $x, \ell_2, \dots, \ell_{s_1}$ isolated ($a$ pegs), so $2\,\mathrm{Fs}(C_x, x) \ge 2a \ge a + 3$.
          - *If $s_1 = 0, t_1 = 1$:* Here $A_1 = \{a_1\} \cup D_1$, $N_{A_1}(a_1) = \{d_1\}$, and $\alpha(D_1) = a$ (odd). Since $\alpha(A_1) = \alpha(D_1)$, $d_1$ lies in every MIS of $D_1$. Decomposing $D_1 - d_1$ into $s_2' \ge 0$ leaves and $t_2' \ge 0$ nontrivial components $F_1, \dots, F_{t_2'}$ ($f_k \in N_{D_1}(d_1) \cap V(F_k)$): we must have $s_2' = 0$ (any leaf at $d_1$ could replace $d_1$ in an MIS), $t_2' \ge 1$, and $\alpha(D_1) = 1 + \sum_{k=1}^{t_2'}\alpha(F_k)$ with $\alpha(F_k - f_k) = \alpha(F_k)$ for all $k$.
            - If $t_2' \ge 2$ is even: $d_1 \to a_1 \to x$ + G1 on $F_1, \dots, F_{t_2'}$ at $d_1$ isolates $x$ ($+1$) and gives $2\,\mathrm{Fs}(C_x, x) \ge 2 + \sum_{k=1}^{t_2'}(\alpha(F_k) + 1) = 1 + a + t_2' \ge a + 3$.
            - If $t_2' \ge 3$ is odd: $d_1 \to a_1 \to x$ + G7 on $(F_1, F_2, F_3)$ + G1 on $F_4, \dots, F_{t_2'}$ at $d_1$ isolates $x$ ($+1$) and gives $2\,\mathrm{Fs}(C_x, x) \ge 2 + (\alpha(F_1) - 1) + \sum_{k=2}^{t_2'}(\alpha(F_k) + 1) = a + t_2' - 1 \ge a + 2$, hence $\ge a + 3$ by parity.
            - If $t_2' = 1$: Here $D_1 = \{d_1\} \cup F_1$, $N_{D_1}(d_1) = \{f_1\}$, and $\alpha(F_1) = \alpha(F_1 - f_1) = a - 1 \ge 2$ (even). Decomposing $F_1 - f_1$ into $s_3 \ge 0$ leaves $z_1, \dots, z_{s_3}$ and $t_3 \ge 0$ nontrivial components $G_1, \dots, G_{t_3}$ ($s_3 + t_3 \ge 1$, $a - 1 = s_3 + \sum_{r=1}^{t_3}\alpha(G_r)$):
              - If $t_3 = 0$ ($s_3 = a - 1 \ge 2$): $d_1 \to a_1 \to x$, then $z_1 \to f_1 \to d_1$ isolates $x, d_1, z_2, \dots, z_{s_3}$ ($s_3 + 1 = a$ pegs), so $2\,\mathrm{Fs}(C_x, x) \ge 2a \ge a + 3$.
              - If $t_3 \ge 1$ is odd: $d_1 \to a_1 \to x$, then $g_1 \to f_1 \to d_1$, then G1 on $G_2, \dots, G_{t_3}$ at $f_1$ leaves $a_1, f_1$ holes outside $G_1, \dots, G_{t_3}$, isolating $x, d_1$, and all $s_3$ leaves at $f_1$, giving $2\,\mathrm{Fs}(C_x, x) \ge 2(2 + s_3) + (\alpha(G_1) - 1) + \sum_{r=2}^{t_3}(\alpha(G_r) + 1) = a + s_3 + t_3 + 1 \ge a + 2$, hence $\ge a + 3$ by parity.
              - If $t_3 \ge 2$ is even: $d_1 \to a_1 \to x$, then G6 on $(d_1, f_1; G_1, G_2)$ + G1 on $G_3, \dots, G_{t_3}$ at $f_1$ leaves $a_1, d_1, f_1$ holes outside $G_1, \dots, G_{t_3}$, isolating $x$ and all $s_3$ leaves at $f_1$, giving $2\,\mathrm{Fs}(C_x, x) \ge 2(1 + s_3) + \sum_{r=1}^{t_3}(\alpha(G_r) + 1) = a + s_3 + t_3 + 1 \ge a + 3$.
      - Otherwise, either $d \ge 3$ (let $u_1' := u_2 \in N_{T'}(u_1) \setminus \{y\}$) or $d = 2$ and $u_1$ has a neighbor $u_1' \in N_{T'}(u_1) \setminus \{y\}$; in both cases $u_1'$ is initially filled and $u_1' \neq y$. Choose $a_1' \in N_{A_1}(a_1)$ by $(P_2)$ on $A_1$ so that $\mathrm{Fs}(A_1, a_1) + \mathrm{Fs}(A_1, a_1') \ge \alpha(A_1) + 1$, and apply G1 to $(A_1, T')$ at $x$:
        1. $a_1' \to a_1 \to x$, then $u_1 \to x \to a_1$ ($A_1$ has hole $a_1'$, $T'$ has holes $\{u_1, y\}$);
        2. $u_1' \to u_1 \to x$, then $a_1 \to x \to u_1$ ($A_1$ has hole $a_1$, $T'$ has holes $\{u_1', y\}$).
        In both outcomes $x$ ends as a hole. Adding these two bounds and applying induction to $T'$ at $\{u_1, y\}$ and $\{u_1', y\}$:
        $$4\,\mathrm{Fs}(T, \{x, y\}) \ge 2\big(\mathrm{Fs}(A_1, a_1') + \mathrm{Fs}(A_1, a_1)\big) + 2\,\mathrm{Fs}(T', \{u_1, y\}) + 2\,\mathrm{Fs}(T', \{u_1', y\})$$
        $$\ge 2(\alpha(A_1) + 1) + (\alpha(T') - 1) + (\alpha(T') - 1) = 2(\alpha(A_1) + \alpha(T')) \ge 2(\alpha(T) - 1),$$
        hence $2\,\mathrm{Fs}(T, \{x, y\}) \ge \alpha(T) - 1$.

This closes the induction and proves Theorem 2. $\blacksquare$

---

## 4. Theorem 1: Complete Proof of REGS Problem 2 for All Unicyclic Graphs

**Theorem 1.** *For every connected unicyclic graph $G$,*
$$\mathrm{Fs}(G) \ge \left\lceil \frac{\alpha(G)}{2} \right\rceil \ge \frac{\alpha(G)}{2}.$$

*Proof.* Let $C_m = (v_0, v_1, \dots, v_{m-1}, v_0)$ ($m \ge 3$) be the unique cycle of $G$.
- If $G \cong C_m$, then by Theorem 3 (Section 2.3), $\mathrm{Fs}(G) \ge \mathrm{Fs}(C_m, 0) \ge \lceil \alpha(C_m)/2 \rceil$.
- Assume now that $G \not\cong C_m$. Since $G$ is connected and unicyclic with $|V(G)| > m$, some vertex of $C_m$ has at least one neighbor outside $V(C_m)$; relabeling $C_m$, choose $v_0 \in V(C_m)$ with $\deg_G(v_0) \ge 3$.

Let $K_0$ be the maximal connected subgraph of $G - \{v_0 v_1, v_0 v_{m-1}\}$ containing $v_0$ (so $K_0$ is a tree with $|V(K_0)| \ge 2$). Decompose $K_0 - v_0$ into $s_0 \ge 0$ leaves $\ell_1, \dots, \ell_{s_0}$ at $v_0$ and $t_0 \ge 0$ nontrivial trees $A_1, \dots, A_{t_0}$ ($|V(A_j)| \ge 2$, with $a_j \in N_{K_0}(v_0) \cap V(A_j)$ and $a_j' \in N_{A_j}(a_j)$); note $s_0 + t_0 \ge 1$. Let $P^* := G - V(K_0)$; then $P^*$ is a single tree on $|V(P^*)| \ge m - 1 \ge 2$ vertices containing the path $v_1 - v_2 - \dots - v_{m-1}$, and $N_G(v_0) \cap V(P^*) = \{v_1, v_{m-1}\}$.

For any independent set $I$ of $G$, $|I \cap V(P^*)| \le \alpha(P^*)$ and $|I \cap V(K_0)| \le s_0 + \mathbf{1}[s_0 = 0] + \sum_{j=1}^{t_0}\alpha(A_j)$, so:
$$\alpha(G) \le s_0 + \mathbf{1}[s_0 = 0] + \sum_{j=1}^{t_0}\alpha(A_j) + \alpha(P^*).$$
Moreover, if $s_0 \ge 1$, any independent set containing $v_0$ can swap $v_0$ for $\ell_1$, giving the exact identity $\alpha(G) = s_0 + \sum_{j=1}^{t_0}\alpha(A_j) + \alpha(P^*)$.

We show that $2\,\mathrm{Fs}(G, v_0) \ge \alpha(G)$ in all cases:

1. **Case 1 ($t_0 \ge 1$ is odd):**
   Then $G - v_0$ has $t_0 + 1$ (even) nontrivial tree components $P^*, A_1, \dots, A_{t_0}$. Starting from hole $v_0$, pair $(P^*, A_1)$ (using edge $v_0 v_1$ on $P^*$, with $v_1' \in N_{P^*}(v_1)$ chosen via $(P_2)$ on $P^*$ so that $\mathrm{Fs}(P^*, v_1) + \mathrm{Fs}(P^*, v_1') \ge \alpha(P^*) + 1$, and $a_1' \in N_{A_1}(a_1)$ chosen via $(P_2)$ on $A_1$) and $(A_2, A_3), \dots, (A_{t_0-1}, A_{t_0})$ at $v_0$ via G1, keeping all $s_0$ leaves untouched. In both orientations of G1 on $(P^*, A_1)$, $v_0$ ends as a hole outside $P^*$ and $A_1$, so the second cycle edge $v_0 v_{m-1}$ never interferes with moves inside $P^*$. Choosing the optimal orientation in each pair and applying $(P_2)$ to the trees $P^*, A_1, \dots, A_{t_0}$:
   $$2\,\mathrm{Fs}(G, v_0) \ge 2s_0 + (\alpha(P^*) + 1) + \sum_{j=1}^{t_0}(\alpha(A_j) + 1) \ge \alpha(G) + s_0 - \mathbf{1}[s_0 = 0] + t_0 + 1 \ge \alpha(G) + 1.$$

2. **Case 2 ($t_0 \ge 2$ is even):**
   Then $G - v_0$ has $t_0 + 1 \ge 3$ (odd) nontrivial tree components $P^*, A_1, \dots, A_{t_0}$. Starting from hole $v_0$, apply G7 to $(P^*, A_1, A_2)$ (using edge $v_0 v_1$ on $P^*$, with $P^*$ receiving adjacent holes $\{v_1, v_1'\}$ where $v_1' \in N_{P^*}(v_1)$) and G1 to $(A_3, A_4), \dots, (A_{t_0-1}, A_{t_0})$, keeping all $s_0$ leaves untouched. Again $v_0$ ends as a hole, so $v_0 v_{m-1}$ causes no interference. Averaging over swapping $A_1 \leftrightarrow A_2$ and applying $(\diamond_2)$ to $P^*$ and $(P_2)$ to $A_1, \dots, A_{t_0}$:
   $$2\,\mathrm{Fs}(G, v_0) \ge 2s_0 + (\alpha(P^*) - 1) + \sum_{j=1}^{t_0}(\alpha(A_j) + 1) \ge \alpha(G) + s_0 - \mathbf{1}[s_0 = 0] + t_0 - 1 \ge \alpha(G).$$

3. **Case 3 ($t_0 = 0$, $s_0 \ge 1$, and $m \ge 4$):**
   Here $\alpha(G) = s_0 + \alpha(P^*)$. Starting from hole $v_0$, execute:
   $$v_2 \to v_1 \to v_0, \qquad v_{m-1} \to v_0 \to v_1.$$
   Because $m \ge 4$, $v_{m-1} \notin \{v_0, v_1, v_2\}$, so both moves are legal. Afterward, $v_0$ returns to being a hole, all $s_0$ leaves at $v_0$ remain untouched and isolated ($+s_0$), and $P^*$ has starting holes $\{v_2, v_{m-1}\}$ (distinct since $m \ge 4$). Applying **Theorem 2** to the tree $P^*$ at $\{v_2, v_{m-1}\}$:
   $$2\,\mathrm{Fs}(G, v_0) \ge 2s_0 + 2\,\mathrm{Fs}(P^*, \{v_2, v_{m-1}\}) \ge 2s_0 + (\alpha(P^*) - 1) = \alpha(G) + s_0 - 1 \ge \alpha(G).$$

4. **Case 4 ($t_0 = 0$, $s_0 \ge 1$, and $m = 3$):**
   Here $v_1 v_2 \in E(P^*)$ and $\alpha(G) = s_0 + \alpha(P^*)$. Starting from hole $v_0$, compare the two G1-style sequences:
   - $v_2 \to v_1 \to v_0$, then $\ell_1 \to v_0 \to v_1$ (leaves $v_0, \ell_1$ holes, $s_0 - 1$ leaves isolated, and $P^*$ with single hole $v_2$);
   - $v_1 \to v_2 \to v_0$, then $\ell_1 \to v_0 \to v_2$ (leaves $v_0, \ell_1$ holes, $s_0 - 1$ leaves isolated, and $P^*$ with single hole $v_1$).
   Adding these and applying $(\star)$ to the tree $P^*$ on edge $v_1 v_2$:
   $$2\,\mathrm{Fs}(G, v_0) \ge 2(s_0 - 1) + \mathrm{Fs}(P^*, v_1) + \mathrm{Fs}(P^*, v_2) \ge 2s_0 - 2 + \alpha(P^*) = \alpha(G) + s_0 - 2.$$
   - If $s_0 \ge 2$, then $2\,\mathrm{Fs}(G, v_0) \ge \alpha(G)$.
   - If $s_0 = 1$ (so $\alpha(G) = 1 + \alpha(P^*)$):
     - If $\alpha(P^*)$ is **odd**, then $\alpha(G)$ is **even**, and $2\,\mathrm{Fs}(G, v_0) \ge \alpha(P^*) = \alpha(G) - 1$ upgrades by parity (since $2\,\mathrm{Fs}(G, v_0)$ is even) to $2\,\mathrm{Fs}(G, v_0) \ge \alpha(G)$.
     - If $\alpha(P^*)$ is **even**, inspect Part 4 of [`proof_edge_sum_trees.md`](proof_edge_sum_trees.md) for the tree edge $v_1 v_2 \in E(P^*)$:
       - In Case 1 (leaf edge), Case 3 ($(\text{odd},\text{odd})$), Case 4 ($(\text{even},\text{even})$), Case 5a, Case 5b, and $P^* = P_3$ ($n = 3$), we directly have $\mathrm{Fs}(P^*, v_1) + \mathrm{Fs}(P^*, v_2) \ge \alpha(P^*) + 1 = \alpha(G)$.
       - In Case 5c ($t_1 = 0, s_1 \ge 1, s_2 = 0, t_2$ odd), [`proof_edge_sum_trees.md`](proof_edge_sum_trees.md) gives $2\,\mathrm{Fs}(P^*, v_1) \ge \alpha(P^*) - 1$ and $2\,\mathrm{Fs}(P^*, v_2) \ge \alpha(P^*) + 1$; since $\alpha(P^*)$ is even, parity upgrades these to $2\,\mathrm{Fs}(P^*, v_1) \ge \alpha(P^*)$ and $2\,\mathrm{Fs}(P^*, v_2) \ge \alpha(P^*) + 2$, so $\mathrm{Fs}(P^*, v_1) + \mathrm{Fs}(P^*, v_2) \ge \alpha(P^*) + 1 = \alpha(G)$.
       - In Case 2 (double stars $S_{s_1, s_2}$, $s_1, s_2 \ge 1$), $\mathrm{Fs}(P^*, v_1) + \mathrm{Fs}(P^*, v_2) \ge \alpha(P^*) + 1$ holds except for $P_4$ ($s_1 = s_2 = 1$), $S_{2,1}$ ($\alpha = 3$ odd), and $S_{2,2}$ ($s_1 = s_2 = 2$). For $P_4$ ($\alpha(G) = 3$, leaves $a$ at $v_1$ and $b$ at $v_2$) and $S_{2,2}$ ($\alpha(G) = 5$, leaves $a_1, a_2$ at $v_1$ and $b_1, b_2$ at $v_2$), executing from hole $v_0$ the 3-move sequence
         $$v_2 \to v_1 \to v_0, \qquad \ell_1 \to v_0 \to v_2, \qquad b_1 \to v_2 \to v_0$$
         (where $b_1 = b$ for $P_4$) leaves holes $\{v_1, v_2, \ell_1, b_1\}$ and terminal independent peg set $\{v_0, a\}$ of size $2 = \lceil 3/2 \rceil$ for $P_4$, and $\{v_0, a_1, a_2, b_2\}$ of size $4 \ge \lceil 5/2 \rceil$ for $S_{2,2}$.

In every case $2\,\mathrm{Fs}(G, v_0) \ge \alpha(G)$, so $\mathrm{Fs}(G) \ge \mathrm{Fs}(G, v_0) \ge \lceil \alpha(G)/2 \rceil \ge \alpha(G)/2$. $\blacksquare$

---

## 5. Theorem 4: 2-Connected Bipartite Outerplanar & Hamiltonian Bipartite Graphs

**Theorem 4.** *Let $G = (A \sqcup B, E)$ be any connected Hamiltonian bipartite graph on $n = 2k \ge 4$ vertices (in particular, any 2-connected bipartite outerplanar graph on $n \ge 4$ vertices). Then:*
1. $\alpha(G) = k$, *and the only maximum independent sets of $G$ are $A$ and $B$.*
2. **`(H1)` holds with $|S| = \alpha(G) - 1$:** *for $I \in \{A, B\}$ and every $h \in I$, there is an independent set $S \subseteq I$ reachable from hole $h$ with $|S| = k - 1 \ge \lceil k/2 \rceil$.*
3. **`(H2)` holds vacuously:** *$\alpha(G - r) = \alpha(G)$ for every $r \in V(G)$.*
4. **`(H3)` holds (and `(P_2)` holds for $k \ge 3$):** *for every $r \in V(G)$, $\mathrm{Fs}(G, r) \ge k - 1$, so $2\,\mathrm{Fs}(G, r) \ge \alpha(G)$ (and $\ge \alpha(G) + 1$ for $k \ge 3$). Also $(\diamond_2)$ and $(\diamond_3)$ hold.*

*Proof.* Let $C$ be a Hamiltonian cycle of $G$ (for a 2-connected outerplanar graph, the outer-face boundary is a Hamiltonian cycle).
1. Since $C \cong C_{2k}$ is a spanning subgraph of $G$, $\alpha(G) \le \alpha(C_{2k}) = k$, and the only independent sets of $C_{2k}$ of size $k$ are its two bipartition classes $A$ and $B$. Since $G$ is bipartite, $A$ and $B$ are independent sets of $G$, proving (1).
2. For $I \in \{A, B\}$, $H := V(G) \setminus I$ is covered by $C$, so Corollary 1A of [`proof_2conn_bip_and_delta3.md`](proof_2conn_bip_and_delta3.md) yields $S \subseteq I$ reachable from hole $h \in I$ with $|S| = k - 1 \ge \lceil k/2 \rceil$.
3. For any $r \in V(G)$, $r$ misses at least one of $A$ or $B$, so $\alpha(G - r) \ge k = \alpha(G)$.
4. Since every $r \in V(G)$ belongs to $A$ or $B$, (2) gives $\mathrm{Fs}(G, r) \ge k - 1$, hence $2\,\mathrm{Fs}(G, r) \ge 2k - 2 \ge k = \alpha(G)$ for all $k \ge 2$, and $2\,\mathrm{Fs}(G, r) \ge k + 1$ for all $k \ge 3$ (yielding $(P_2), (\star), (P_3)$). For any edge $uv \in E(G)$:
   - If $k = 2$ ($G \cong C_4$, which has no bipartite chords), $(\diamond_2)$ and $(\diamond_3)$ hold by Theorem 3.
   - If $k \ge 3$ and $uv \in E(C)$, by rotational symmetry $\{u, v\} = \{0, 1\}$, and Section 2.3 uses only edges of $C$ to reach $\{1, 3, \dots, 2k - 3\} \subseteq B$ of size $k - 1$, yielding $(\diamond_2)$ and $(\diamond_3)$.
   - If $k \ge 3$ and $uv \notin E(C)$ is a chord, rotate $C = (0, 1, \dots, 2k - 1, 0)$ so $u = 0 \in A$ and $v = 2j + 1 \in B$ with $1 \le j \le k - 2$, and execute the 3-phase chord move sequence from starting holes $\{0, 2j + 1\}$:
     1. *Phase 1 ($j$ moves):* For $i = j, j - 1, \dots, 1$ sequentially, execute $2i - 1 \to 2i \to 2i + 1$ (leaving pegs $\{3, 5, \dots, 2j + 1\}$ and holes $\{0, 1, 2, 4, \dots, 2j\}$ on $\{0, \dots, 2j + 1\}$, while $\{2j + 2, \dots, 2k - 1\}$ remains full).
     2. *Phase 2 ($2$ moves, using the chord $0v$):* If $1 \le j \le k - 3$, execute $2k - 2 \to 2k - 1 \to 0$ followed by $v \to 0 \to 1$; if $j = k - 2$ (so $v = 2k - 3$), execute $2k - 2 \to v \to 0$ followed by $2k - 1 \to 0 \to 1$. (In both cases $1$ is filled, $v$ and $2k - 2, 2k - 1, 0$ are holes.)
     3. *Phase 3 ($k - j - 2$ moves, vacuous if $j = k - 2$):* For $i = j + 1, j + 2, \dots, k - 2$ sequentially, execute $2i + 1 \to 2i \to 2i - 1$.
     The resulting peg set is $S = \{1, 3, \dots, 2k - 5\} \subseteq B$ (independent in $G$ since $G$ is bipartite) of size $k - 2$. Hence $2\,\mathrm{Fs}(G, \{u, v\}) \ge 2k - 4 \ge k - 1 = \alpha(G) - 1$ ($(\diamond_2)$) and $\mathrm{Fs}(G, v) + \mathrm{Fs}(G, \{u, v\}) \ge (k - 1) + (k - 2) = 2k - 3 \ge k = \alpha(G)$ ($(\diamond_3)$) for all $k \ge 3$. $\blacksquare$

---

## 6. Cactus Graphs: Exact Status & 5-Move $(C_4, C_4)$ Macro

For **cactus graphs** (connected graphs in which every 2-connected block is $K_2$ or $C_m$, $m \ge 3$):
1. Theorem 3 proves **`(H1)`** and **`(H2)`** for every 2-connected block $C_m$ ($m \ge 3$). Moreover, because $\alpha(C_m) = \alpha(C_m - r)$ always, **Case A of Leaf-Block Reduction ([`proof_block_cut_reduction.md`](proof_block_cut_reduction.md), Theorem 1) never occurs** on cactus graphs—so `(L1)` is completely unneeded.
2. In [`proof_block_cut_reduction.md`](proof_block_cut_reduction.md), §4.2, the Bridge A obstruction occurred at cut-vertices $r$ adjacent to multiple $C_4$ components (such as $C_4 - r - C_4$, where $C_4$ fails $(P_2)$). This obstruction is resolved directly by the following **5-Move $(C_4, C_4)$ Macro**:

   **Lemma (5-Move $(C_4, C_4)$ Macro).** *Let $r$ be a hole in a cactus graph $F$, and let $C_1 = (0, 1, 2, 3, 0)$ and $C_2 = (4, 5, 6, 7, 4)$ be two $C_4$ components of $F - r$ attached to $r$ via single bridges $r0$ and $r4$. Executing:*
   $$1 \to 0 \to r, \quad 4 \to r \to 0, \quad 3 \to 0 \to r, \quad 6 \to 5 \to 4, \quad r \to 4 \to 5$$
   *leaves $r, 0, 1, 3, 4, 6$ as holes, $\{2\}$ isolated in $C_1$, and $\{5, 7\}$ as an independent set in $C_2$ (total $3$ pegs instead of $1 + 1 = 2$), without touching any other component of $F - r$.* $\blacksquare$

   In particular, at any cut-vertex $r$ with $s_r = 0$ and components $C_1, \dots, C_{t_r}$ ($t_r \ge 2$ even) where $\alpha(F) = 1 + \sum \alpha(C_i)$:
   - If at least one $C_i \not\cong C_4$ satisfies $(P_2)$ and the rest satisfy $(\star)$, G1 pairing gives $2\,\mathrm{Fs}(F, r) \ge 1 + \sum \alpha(C_i) = \alpha(F)$.
   - If all $C_i \cong C_4$, applying the 5-Move $(C_4, C_4)$ Macro to $(C_1, C_2)$ ($3$ pegs) and G1 to the remaining pairs ($1$ peg each) yields $3 + (t_r - 2) = t_r + 1 = \lceil (2t_r + 1)/2 \rceil = \lceil \alpha(F)/2 \rceil$.
   (Similarly, for $t_r \ge 3$ odd with all $C_i \cong C_4$: first apply the macro to $(C_1, C_2)$ (leaving $0, 4$ as holes and $r$ as a hole) and G1 to $(C_3, C_4), \dots, (C_{t_r-2}, C_{t_r-1})$ at $r$ (leaving $r$ as a hole). For each G1-paired pair $(C', C'')$ where $C' = (a, b, c, d, a)$ is attached to $r$ via $ra$ and receives hole $b$, and $C'' = (a', b', c', d', a')$ is attached to $r$ via $ra'$ and receives hole $a'$, executing $d \to c \to b,\; a \to b \to c$ in $C'$ leaves single peg $\{c\}$ (avoiding $a$) and executing $c' \to b' \to a',\; a' \to d' \to c'$ in $C''$ leaves single peg $\{c'\}$ (avoiding $a'$). Thus every neighbor of $r$ in $C_1, \dots, C_{t_r-1}$ ends as a hole; finally, on $C_{t_r} = (8, 9, 10, 11, 8)$ attached to $r$ via $r8$, executing $9 \to 8 \to r,\; 11 \to 10 \to 9$ leaves $\{r, 9\}$ as an independent peg set (since $8, 10$ and all neighbors of $r$ in $C_1, \dots, C_{t_r-1}$ are holes), giving total size $3 + (t_r - 3) + 2 = t_r + 2 > \lceil (2t_r + 1)/2 \rceil$.)

   *Open boundary for full cactus REGS:* Lifting $(\star)$ and $(P_3)$ globally across arbitrary cactus graphs (including degree-2 cycle vertices and multi-cycle bridges) remains to be written out in full inductive generality; exhaustively and in random tests up to $n = 16$, zero failures occur for any of REGS, $(\star)$, $(P_3)$, $(\diamond_2)$, $(\diamond_3)$, `(L1)`, or $(P_2)$ (on $G \not\cong C_4$).

---

## 7. Exhaustive & Random Computational Verification

All intermediate lemmas, macros, and conjectures in this document were tested in C++ (and Python for explicit move-sequence verification) in `sprint-p13/`:

| Program | Scope | Property Checked | Tested Count | Failures |
|---|---|---|---|---|
| `w6_check_cycles_and_exhaustive` | Cycles $C_m$, $m = 4..20$ | `(H1)` (`RF-from-any-h-in-I`) | $17$ cycles (all $h \in I$) | **0** |
| `w6_check_cycles_and_exhaustive` | All cactus graphs $n = 3..8$ | REGS, $(\star)$, $(P_3)$, `(L1)`, $(P_2)$ ($G \not\cong C_4$) | $2{,}784{,}447$ cactus ($1{,}508{,}761$ unicyclic) | **0** |
| `w6_test_unicyclic_cactus` | Random $C_4$-unicyclic $n = 5..16$ | REGS, $(\star)$, $(P_2)$, $(P_3)$, $(\diamond_2)$, $(\diamond_3)$, `(L1)` | $9{,}200$ graphs | **0** |
| `w6_test_unicyclic_cactus` | Random unicyclic $n = 4..16$ | REGS, $(\star)$, $(P_3)$, $(\diamond_2)$, $(\diamond_3)$, `(L1)`, $(P_2)$ ($G \not\cong C_4$) | $10{,}200$ graphs | **0** |
| `w6_test_unicyclic_cactus` | Random cactus $n = 4..16$ | REGS, $(\star)$, $(P_3)$, $(\diamond_2)$, $(\diamond_3)$, `(L1)`, $(P_2)$ ($G \not\cong C_4$) | $10{,}200$ graphs | **0** |
| `w6_check_trees_n8` + `w6_check_all_trees_two_holes` | All labeled trees $n = 3..8$ | Theorem 2: $2\,\mathrm{Fs}(T, \{x, y\}) \ge \alpha(T) - 1$ ($\forall x \neq y$) | $280{,}391$ trees | **0** |
| `w6_check_outerplanar` | All labeled 2-conn outerplanar $n = 3..10$ | `(H1)` ($522{,}274$ triples), `(H2)` ($54{,}807$ pairs), $(\star)$, $(P_3)$, $(P_2)$ ($G \not\cong C_4$) | $26{,}232$ graphs | **0** |
| `w6_test_cycle_vertex_cactus` | All cactus $n = 3..7$ + random $n = 8..15$ | $2\,\mathrm{Fs}(G, v) \ge \alpha(G)$ at all cycle vertices $v$ | Exhaustive $n \le 7$ + $5{,}900$ random | **0** |
