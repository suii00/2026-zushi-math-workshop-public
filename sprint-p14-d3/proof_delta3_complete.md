# Complete Proof & Discharging Ledger for Planar Graphs of Girth $\ge 5$ and $\delta(G) \ge 3$

> **Status Summary (Verified Audit — Problem Remains OPEN)**: *"Every planar graph of girth $\ge 5$ and $\delta(G) \ge 3$ admits a good edge-labeling"* is **NOT yet a theorem**: a discharging proof yields no result until the final case closes, and **3 well-isolated residual case families remain open** (despite closing `Gap 4` across neutral `(4,4,3,3,3)` and `(4,4,3,3,3,3)` `(4,4)`-neighbors and shared `deg(14)=4` in `4c-iii/iv`, clean rings and `1d` neutral 5-faces in `Gap 1`, `(4,3^5)`-6-face cases in `Gap 3`, non-T1–T2 mixed surrounds in `Gap 2`, `C1`, `R16b` Embedding A, `(3^8)`–`(3^{11})`, and the $7^+$-face $+1/2$ refinement).  
> Crucially, on all 3 remaining residual case families, every planar neighborhood forces adjacent **Type-1** ($\deg_{V_1}=1$) and **Type-2** ($\deg_{V_1}=2$) boundary vertices—precisely the regime where our **Black-Box No-Go Theorem** (Section 2) proves that the current unmodified-$G_1$ local cut approach **cannot reach**.

*(Verification Scope Note: The general cut theorems Lemma 3, Leaf-Boundary Island Lemma, Lemma 3B, Lemma 3C, Type-2 Absorption, and Candidate A are formally verified in Lean 4.36 in `lean/problem14-cut-reductions/`. Per-configuration reducibility checks below are C++ enumerations over all planar girth-$\ge 5$ chord sets on the listed outer vertices and all non-crossing partitions of $W$ [using `check_homomorphic_ids` for single-vertex pinching only]; random outer-graph tests `AdvG1` / `500/500` / `900/900` are **non-exhaustive random sanity checks** on the C++ checker and are NOT exhaustive proofs.)*

---

## 1. Theorem Statement & Architecture

### 1.1 Definitions and Goal Theorem

Let $G = (V, E)$ be a simple graph. An injective edge-labeling $\lambda : E(G) \to \mathbb{R}$ (equivalently, a total linear order on $E(G)$) is **good** if every simple cycle $C$ in $G$ contains at least **two local minima** under $\lambda$—that is, at least two edges $e \in E(C)$ strictly smaller than both adjacent edges of $C$. Equivalently, in the edge-addition process along the increasing order $e_1 < e_2 < \dots < e_m$, no newly added edge $e_k = \{a,b\}$ closes a cycle in which some vertex $u$ can reach both $a$ and $b$ via strictly increasing paths using edges in $\{e_1, \dots, e_{k-1}\}$.

**Goal Theorem (Problem 14, $\delta(G) \ge 3$ Restriction).** *Every finite planar graph $G$ of girth $g(G) \ge 5$ and minimum degree $\delta(G) \ge 3$ admits a good edge-labeling.*

**Scope & Verification Status:**
- **100% Unconditionally Proved:**
  - All general cut theorems in Section 2: Lemma 3, Edge-Split Lemma 3B, Lemma 3C, Type-2 Absorption (Lean-verified in [`lean/problem14-cut-reductions/`](../lean/problem14-cut-reductions/)), **Candidate A (5-Band Edge-Split Type-2 Absorption)** (proved completely in Section 2.2), and the **Black-Box No-Go Theorem** (proved completely in Section 2.3).
  - Phase 1 vertex non-negativity (V1/V2 with $7^+$-face $+1/2$ refinement) and face classification across all 377 5-face degree patterns and 92 6-face $(3,4,5^+)$-patterns ([`p14d3_ledger_audit.py`](p14d3_ledger_audit.py)).
  - Phase 0 pre-elimination of all baseline [`sprint-p14/`](../sprint-p14/) configurations plus all newly closed `sprint-p14-d3/` configurations: `B1-strong`, `R16b` (including Embedding A), `R17`, `H12-6face-end`, `A2a`, `Crowded (4,4,3,4,3)`, `(3^8)`–`(3^{11})`, `(4,3^4)` adj/opp `(4,3^6)`-7-face, `C1` (via `C1 + P2`), `1a` (`F_L=(4,3,4,4,3)+F_{78}=(4,4,3,3,3)` and homomorphic `8=11`), `1b` (clean ring & homomorphic `8=11`, `9=10`), `1c` (clean ring), `1d` (unique neutral 5-face ring), `Gap 3` with `(4,3^5)`-6-faces, `Gap 4 (4a–4e)` (closed for all neutral `(4,4,3,3,3)` / `(4,4,3,3,3,3)` `(4,4)`-neighbors and shared `deg(14)=4` in `4c-iii/iv`), and `Gap 2` (`G2-1a..h`, `G2-2a..b`, `G2-3a..b`).
- **Proved Modulo 3 Irreducible Residual Subcases (Section 4):**
  - Only 3 small subcases remain open under unmodified-$G_1$ cuts, each hitting Type-1–Type-2 adjacency and the Black-Box No-Go barrier.

### 1.2 Global Obstructions & 2-Connectivity Reduction

Global structural walls recorded in [`sprint-p14/routes_and_lit.md`](../sprint-p14/routes_and_lit.md) and [`sprint-p14/sprint_report.md`](../sprint-p14/sprint_report.md) explain why global greedy/arboreal methods fail on girth-$\ge 5$ planar graphs:
- **Linear-forest / edge-partition barriers:** `dsa <= 2` fails; the global edge bound $m \le \frac{3}{2}n$ wall and Dvořák–Norin barrier block purely density-based decompositions (`SphereRing(2,0)` has $n=26, m=40$).
- Hence the proof proceeds via **minimal counterexample + reducible configurations + Euler Form 2 discharging**.

**2-Connectivity & Induction Scope (Critical Subtlety).**
1. **Block Decomposition:** Every simple cycle $C$ of a graph $G$ lies inside a single 2-connected component (block) of $G$. Hence $G$ admits a good edge-labeling if and only if each 2-connected block of $G$ admits one.
2. **Degree-Drop Caveat on Cut Reductions:** In any local cut reduction removing $V_0 \cup V_1$ from $G$ to form the smaller planar girth-$\ge 5$ graph $G_1 = G - (V_0 \cup V_1)$, boundary vertices $v \in V_2$ lose incident edges to $V_0 \cup V_1$, so $d_{G_1}(v)$ can drop to $1$ or $2$. Therefore, while discharging uses $\delta(G) \ge 3$ and 2-connectivity (so every face boundary is a simple cycle, and vertices of degree $\le 2$ do not exist in $G$), the induction hypothesis invoked on $G_1$ assumes $G_1$ is good-edge-labelable within the **full Problem 34 class** (all planar graphs of girth $\ge 5$), rather than requiring $\delta(G_1) \ge 3$ on the reduced graph itself. (Any future standalone proof purely inside $\delta(G) \ge 3$ would additionally need degree-$\ge 3$ repair gadgets on $G_1$, which likewise face the constraints in Section 2.3(ii).)

---

## 2. General Cut Theorems & Black-Box Barrier

In every cut theorem below, $H \subseteq G$ is a reducible configuration with vertex partition $V(H) = V_0 \sqcup V_1 \sqcup V_2$, where:
- $V_0$ is the **strict interior**: $N_G(V_0) \subseteq V(H)$ (no edges to $G \setminus V(H)$).
- $V_1 = W$ is the **boundary of Type-1 vertices**: each $w \in V_1$ has at most one external neighbor outside $V(H)$. Let $F_1 := E_G(V_1, V(G) \setminus V(H))$ be the set of cut edges incident to $V_1$, and partition $V_1$ into **blocks** $B_a = \{w \in V_1 : a_w = a\}$ indexed by external vertices $a \in V(G) \setminus V(H)$.
- $V_2$ is the **attachment set** (Type-2/arbitrary boundary): vertices of $V(H)$ permitted to have multiple neighbors in $V(G) \setminus V(H)$.
- $G_1 := G - (V_0 \cup V_1)$ is the reduced graph (note $V_2 \subseteq V(G_1)$).

### 2.1 Lean-Verified Cut Reductions (`lean/problem14-cut-reductions/`)

All four baseline cut theorems are formally verified in Lean 4 in [`lean/problem14-cut-reductions/`](../lean/problem14-cut-reductions/):

1. **Lemma 3 (1-Island Cut, [`Lemma3.lean`](../lean/problem14-cut-reductions/Lemma3.lean)):**
   - Predicates: `IsOneIsland` (L15), `IsStarSeparated` (L22), `IsBoundaryV2` (L32).
   - `lemma3_star_separated_cut` (L352): If $V_2 = \emptyset$ and every block $B_a$ of $V_1$ is star-separated in $H$ (no block $B_a$ has two vertices joined by a strictly monotone path in a good ordering of $H$, or equivalently putting $F_1 < E(H) < E(G_1)$ or $E(G_1) < E(H) < F_1$ with no $H$-increasing path inside any block), then any good labeling of $G_1$ extends to a good labeling of $G$.
   - `leaf_boundary_island_lemma` (L941): Formalizes the boundary-leaf special case under `hgirth : GirthGe5 G`.

2. **Lemma 3B (Edge-Split 1-Island Cut, [`Lemma3BC.lean`](../lean/problem14-cut-reductions/Lemma3BC.lean)):**
   - Predicates: `IsEdgeSplitC1` (L243), `IsEdgeSplitC2'` (L250), `IsEdgeSplitC3'` (L261).
   - `lemma3B_edge_split` (L359): Partitions $V_1 = W^- \sqcup W^+$ and $F_1 = F_1^- \sqcup F_1^+$ with band order $F_1^- < E(H) < E(G_1) < F_1^+$ (when $V_2 = \emptyset$). Requires $(H, \lambda|_H)$ good, no strictly increasing path from $W^-$ to $W^+$ (`split_no_inc`), each $B_a \cap W^-$ having an interior local min on every $H$-path (`C2'`), and each $B_a \cap W^+$ having $\ge 2$ local mins in $(+\infty, P, +\infty)$ (`C3'`).

3. **Lemma 3C (Post-$F$ Escape 1-Island Cut, [`Lemma3BC.lean`](../lean/problem14-cut-reductions/Lemma3BC.lean)):**
   - Predicates: `IsLemma3C_E1` (L1331), `IsLemma3C_E2` (L1346), `IsLemma3C_E3` (L1364), `RankFBlockDistinct` (L1388), `lemma3CLabeling` (L1395).
   - `lemma3C_post_F_escape` (L1698): Splits $E(H) = H^- \sqcup H^+$ via a rank cutoff $k$ in the 4-band order $H^- < F_1 < E(G_1) < H^+$ (no $V_2$ vertices), allowing an escape edge of $H$ to sit above $E(G_1)$.

4. **Type-2 Absorption ([`Type2Absorption.lean`](../lean/problem14-cut-reductions/Type2Absorption.lean)):**
   - Predicates: `IsDecent` (L276) with fields `no_t2_t2`, `no_t2_t2_dist2`, `no_t1_t2`, `decent_22`, `decent_12`; `IsSwellWithoutC` (L301) with fields `h_sub`, `h_induced_V01`, `t0_no_ext`, `t1_le1_ext`; `HasBlockInteriorMin` (L313).
   - `type2_absorption` (L2674): Using $F_1 < H^- < E(G_1) < H^+$, handles non-empty $V_2$ provided $H$ contains no $V_2$–$V_2$ edges (`no_t2_t2`), no $V_2$–$V_2$ paths of length 2 (`no_t2_t2_dist2`), and no $V_1$–$V_2$ edges (`no_t1_t2`), with `h_induced_V01` inducedness on $(V_0 \cup V_1) \times V(H)$.
   - `not_type2_absorption_without_induced` (L2874): Counterexample theorem proving `h_induced_V01` cannot be omitted.

---

### 2.2 New Theorem: Candidate A — 5-Band Edge-Split Type-2 Absorption

We now present and completely prove **Candidate A**, which strictly unifies `Type2Absorption` ($W^+ = \emptyset$) and `Lemma 3B` ($V_2 = \emptyset$) under the 5-band order
$$F_1^- \;<\; H^- \;<\; E(G_1) \;<\; H^+ \;<\; F_1^+.$$

#### Formal Statement

**Theorem (Candidate A: 5-Band Edge-Split Type-2 Absorption).** *Let $H \subseteq G$ be a subgraph with vertex partition $V(H) = V_0 \sqcup V_1 \sqcup V_2$, write $W := V_1$ and $G_1 := G - (V_0 \cup V_1)$, and let $\mathrm{rank} : E(H) \to \{0, \dots, |E(H)|-1\}$ be a bijection together with a cutoff $k \in \{0, \dots, |E(H)|\}$ setting $H^- := \{e \in E(H) : \mathrm{rank}(e) < k\}$ and $H^+ := \{e \in E(H) : \mathrm{rank}(e) \ge k\}$, and a partition $W = W^- \sqcup W^+$, inducing $F_1 = F_1^- \sqcup F_1^+$ via $F_1^\pm := \{e \in E_G(W, V(G)\setminus V(H)) : e \text{ incident to } W^\pm\}$. Assume the following 7 hypotheses hold:*

1. **`IsSwellWithoutC` + `no_t2_t2` / `no_t2_t2_dist2` / `no_t1_t2`:**
   - $H$ is a subgraph of $G$ satisfying `(V_0 ∪ V_1) × V(H)` inducedness ($E_G(V_0 \cup V_1, V(H)) \subseteq E(H)$), `t0_no_ext` ($N_G(V_0) \subseteq V(H)$), and `t1_le1_ext` (each $w \in W$ has at most one edge in $F_1 := E_G(W, V(G)\setminus V(H))$, partitioning $W$ into blocks $B_a = \{w \in W : a_w = a\}$ for $a \in V(G)\setminus V(H)$).
   - $H$ has no $V_2$–$V_2$ edge (`no_t2_t2`), no $V_2$–$V_2$ path of length $2$ (`no_t2_t2_dist2`), and no $V_1$–$V_2$ edge (`no_t1_t2`). In particular $E(H) \cap E(G_1) = \emptyset$, every simple $H$-path between distinct vertices of $V_2$ has length $L \ge 3$, and every simple $H$-path from $W$ to $V_2$ with internal vertices in $V_0$ has length $L \ge 2$.
2. **Good Labeling of $H$:** $(H, \mathrm{rank})$ is a good edge-labeling of $H$.
3. **`decent_22`:** On every simple $H$-path $P = (e_0, \dots, e_{L-1})$ between distinct $v_1, v_2 \in V_2$ with internal vertices in $V_0 \cup V_1$, let $\mathrm{PathIsImin}_P(i)$ mean that $e_i$ is a local minimum in $P$ (smaller than adjacent edges in $P$) and either $0 < i < L-1$ or $e_i \in H^-$. Then either:
   - at least $2$ indices $i \in \{0, \dots, L-1\}$ satisfy $\mathrm{PathIsImin}_P(i)$, or
   - there exist $0 \le j_1 < i < j_2 \le L-1$ with $e_{j_1} \in H^+$, $e_{j_2} \in H^+$, and $\mathrm{PathIsImin}_P(i)$.
4. **`decent_12^-`:** On every simple $H$-path $P = (e_0, \dots, e_{L-1})$ from $w \in W^-$ ($e_0$ incident to $w$) to $v \in V_2$ ($e_{L-1}$ incident to $v$) with all internal vertices in $V_0$, there exists $i \in \{1, \dots, L-1\}$ satisfying $\mathrm{PathIsImin}_P(i)$ (equivalently: $e_i < e_{i-1}$, either $i = L-1$ or $e_i < e_{i+1}$, and if $i = L-1$ then $e_{L-1} \in H^-$).
5. **`decent_12^+`:** On every simple $H$-path $P = (e_0, \dots, e_{L-1})$ from $w \in W^+$ to $v \in V_2$ with all internal vertices in $V_0$:
   - if $e_{L-1} \in H^+$, then the padded sequence $(+\infty, e_0, \dots, e_{L-1})$ has a local minimum at some $i \in \{0, \dots, L-2\}$;
   - if $e_{L-1} \in H^-$, then the doubly padded sequence $(+\infty, e_0, \dots, e_{L-1}, +\infty)$ has at least $2$ local minima in $\{0, \dots, L-1\}$.
6. **`split_no_inc`:** No vertex of $W^+$ is reachable from any vertex of $W^-$ via a strictly increasing path (equivalently, strictly increasing edge-sequence) in $(H, \mathrm{rank})$.
7. **Block Conditions (`W^-` and `W^+`):** For every block $B_a$ and every simple $H$-path $P = (e_0, \dots, e_{L-1})$ between distinct $w_1, w_2 \in B_a$:
   - if $w_1, w_2 \in W^-$, then $P$ has an interior local minimum ($1 \le i \le L-2$ with $e_{i-1} > e_i < e_{i+1}$);
   - if $w_1, w_2 \in W^+$, then $(+\infty, e_0, \dots, e_{L-1}, +\infty)$ has at least $2$ local minima in $\{0, \dots, L-1\}$.

*Then for ANY good edge-labeling $\lambda_1$ of $G_1$, the 5-band total order $\lambda$ on $E(G) = F_1^- \sqcup H^- \sqcup E(G_1) \sqcup H^+ \sqcup F_1^+$ extending $\mathrm{rank}|_{H^-}$, $\lambda_1$, and $\mathrm{rank}|_{H^+}$ in the order $F_1^- < H^- < E(G_1) < H^+ < F_1^+$ (with any injective tie-breaking inside $F_1^-$ and inside $F_1^+$) is a good edge-labeling of $G$.*

#### Verification of Exact Correspondence with `CandAChecker` (`p14d3_cut_verify_all2.cpp`)

Direct inspection of `CandAChecker` in [`p14d3_cut_verify_all2.cpp`](p14d3_cut_verify_all2.cpp#L55-L186) confirms a 1-to-1 match with Hypotheses 1–7:
- `CandAChecker::init` (L64–105): collects `paths_22` (`cur_e.size() >= 3`, rejecting T2–T2 and T2–T0/T1–T2 dist-2), `paths_12` (`cur_e.size() >= 2`, rejecting T1–T2, internal vertices `type[v] == 0`), and `all_w_paths` (all simple $H$-paths between distinct `type == 1` vertices).
- `CandAChecker::penalty` (L107–185): checks good ordering of `H` via increasing reachability bitmasks `R[u]` (L112–122), `decent_22` (L123–134), `decent_12^-` (L137–144), `decent_12^+` (L145–159), `split_no_inc` via `(R[w] & W_plus) == 0` for `w in W^-` (L161–162), and `W^-`/`W^+` block conditions on `all_w_paths` within the same `blk_of` (L166–183).

#### Complete Proof of Candidate A

Let $C$ be an arbitrary simple cycle in $G$. By `IsSwellWithoutC` and `no_t2_t2`, $E(G)$ is the disjoint union $F_1^- \sqcup H^- \sqcup E(G_1) \sqcup H^+ \sqcup F_1^+$. If $E(C) \subseteq E(H)$ or $E(C) \subseteq E(G_1)$, then $C$ has $\ge 2$ local minima because $\mathrm{rank}$ is good on $H$ and $\lambda_1$ is good on $G_1$. Hence assume $C$ intersects both $E(H)$ and $E(G_1) \cup F_1$ (note any cycle using $F_1$ must also use $E(H)$, since $F_1$ joins $W \subseteq V(H)$ to $V(G)\setminus V(H)$).

**Step 1 (Minimal $H$-pieces $S$ and internal-$V_1$ suffixes).**
Partition $C$ cyclically into **maximal contiguous $H$-subpaths** $M_1, \dots, M_s$ ($s \ge 1$) alternating with **maximal contiguous $(E(G_1) \cup F_1)$-subpaths** $T_1, \dots, T_s$. Within each $M_j$, split at every internal $V_2$-vertex visited by $M_j$ to write $M_j = S_{j,1} \cdot S_{j,2} \cdots S_{j,q_j}$ ($q_j \ge 1$), where each **piece** $S$ has endpoints in $V_2 \cup W$ and **no internal vertex in $V_2$**. Each piece $S$ falls into one of three classes:
1. **$V_2$–$V_2$ piece ($S \in \text{paths\_22}$):**
   If Branch 2 of `decent_22` holds ($j_1 < i < j_2$ with $e_{j_1}, e_{j_2} \in H^+$) and Branch 1 fails (so $i$ is the unique $\mathrm{PathIsImin}_S$), then the prefix $(e_0, \dots, e_{j_1})$ must have all edges in $H^+$ (otherwise its minimum $e_m \in H^-$ would satisfy $m < j_1 < i$ and $\mathrm{PathIsImin}_S(m)$, contradiction), and symmetrically $(e_{j_2}, \dots, e_{L-1}) \subseteq H^+$. Thus every $V_2$–$V_2$ piece $S$ satisfies:
   - either $S$ has $\ge 2$ $\mathrm{PathIsImin}_S$ indices (at least one in $\{0,\dots,L-2\}$ and at least one in $\{1,\dots,L-1\}$), or
   - $S$ has $1$ interior $\mathrm{PathIsImin}_S$ (at $0 < i < L-1$) and **both** end edges $e_0, e_{L-1}$ lie in $H^+$ (`> E(G_1)`).
   In particular, $S$ can be neither strictly increasing nor strictly decreasing, and always has $\ge 1$ $\mathrm{PathIsImin}_S$ in $\{0,\dots,L-2\}$ and $\ge 1$ in $\{1,\dots,L-1\}$.

2. **$W$–$V_2$ piece ($S$ from $w_1 \in W$ to $v \in V_2$, no internal $V_2$-vertex):**
   Let $w^* \in W$ be the last $W$-vertex on $S$ before $v$ (possibly $w^* = w_1$). Write $S = P_1 \cdot P_2$ where $P_1 = (c_0, \dots, c_{r-1})$ ($r \ge 0$) goes from $w_1$ to $w^*$ (`all_w_paths` if $r \ge 1$) and $P_2 = (e_0, \dots, e_{L-1}) \in \text{paths\_12}$ ($L \ge 2$) goes from $w^*$ to $v$ with internal vertices in $V_0$. Consider the 4 sign combinations of $(w_1, w^*)$ when adjacent outside $S$ at $w_1$ to $f_{w_1} \in F_1$:
   - **Case A ($w_1 \in W^-, w^* \in W^-$):** By `decent_12^-` on $P_2$, there is $i \in \{1, \dots, L-1\}$ with $\mathrm{PathIsImin}_{P_2}(i)$. Since $i \ge 1$, its left neighbor $e_{i-1}$ lies in $P_2 \subseteq S$, so $e_i$ is $\mathrm{PathIsImin}_S(r+i)$ at index $r+i \ge 1$ (strictly after $f_{w_1}$). Also $f_{w_1} \in F_1^-$ (`LOW`).
   - **Case B ($w_1 \in W^-, w^* \in W^+$):** If $r=0$, impossible since $w_1 = w^*$. Thus $r \ge 1$, and by `split_no_inc`, $w^* \notin R[w_1]$, so $P_1$ is **not** strictly increasing ($r \ge 2$ and $\exists j \in \{1,\dots,r-1\}$ with $c_{j-1} > c_j$).
     - If $e_{L-1} \in H^+$, `decent_12^+` gives a local min $i \in \{0, \dots, L-2\}$ of $(+\infty, P_2)$. If $i \ge 1$, $e_i$ is an interior local min of $S$. If $i = 0$ ($e_0 < e_1$), either $c_{r-1} > e_0$ (so $e_0$ is an interior local min of $S$) or $c_{r-1} < e_0$, in which case $\min(c_j, \dots, c_{r-1}, e_0)$ is an interior local min of $S$ in $\{c_j, \dots, c_{r-1}\}$.
     - If $e_{L-1} \in H^-$, `decent_12^+` gives $\ge 2$ local mins $0 \le i_1 < i_2 \le L-1$ in $(+\infty, P_2, +\infty)$. The second min $i_2 \ge 1$ gives $\mathrm{PathIsImin}_S(r+i_2)$; if $i_1 \ge 1$ then both are $\mathrm{PathIsImin}_S$, and if $i_1 = 0$ then $(c_j, \dots, c_{r-1}, e_0)$ supplies an earlier interior local min strictly before $e_{i_2}$.
     Thus in all subcases of Case B, $S$ has $\ge 1$ $\mathrm{PathIsImin}_S$ at index $\ge 1$ (and $\ge 2$ when $e_{L-1} \in H^-$), while $f_{w_1} \in F_1^-$.
   - **Case C ($w_1 \in W^+, w^* \in W^+$):** Here $f_{w_1} \in F_1^+ > E(H)$.
     - If $e_{L-1} \in H^+$, `decent_12^+` gives $i \in \{0,\dots,L-2\}$ local min of $(+\infty, P_2)$. If $i \ge 1$, $e_i$ is an interior local min of $S$; if $i = 0$ ($e_0 < e_1$), then since $f_{w_1} > E(H)$, $\min(f_{w_1}, P_1, e_0, e_1)$ is a genuine local min of $(f_{w_1}, S)$ in $\{c_0, \dots, c_{r-1}, e_0\}$, strictly before $e_{L-1}$.
     - If $e_{L-1} \in H^-$, `decent_12^+` gives $0 \le i_1 < i_2 \le L-1$ in $(+\infty, P_2, +\infty)$. Then $i_2 \ge 1$ gives $\mathrm{PathIsImin}_S(r+i_2)$, and either $i_1 \ge 1$ (second $\mathrm{PathIsImin}_S$ before $r+i_2$) or $i_1 = 0$ ($\min(f_{w_1}, P_1, e_0, e_1)$ gives a strictly earlier local min in $(f_{w_1}, S)$). Thus $(f_{w_1}, S)$ has $\ge 2$ local mins when $e_{L-1} \in H^-$, and $\ge 1$ strictly before $e_{L-1}$ when $e_{L-1} \in H^+$.
   - **Case D ($w_1 \in W^+, w^* \in W^-$):** Here $r \ge 1$. By `split_no_inc`, $w_1 \notin R[w^*]$, so $P_1$ is **not** strictly decreasing from $w_1$ to $w^*$ (in particular $r \ge 2$, and $\exists j \in \{0, \dots, r-2\}$ with $c_j < c_{j+1}$). Since $f_{w_1} \in F_1^+ > E(H)$, $\min(f_{w_1}, c_0, \dots, c_{j+1})$ is an interior local min in $\{c_0, \dots, c_{r-2}\}$. Meanwhile `decent_12^-` on $P_2$ gives $\mathrm{PathIsImin}_S(r+i)$ with $i \ge 1$. Since $r-2 < r+1$, these are **two disjoint** $\mathrm{PathIsImin}_S$ inside $(f_{w_1}, S)$!

   Crucially, in **all four cases (A–D)**, going from $v$ toward $w_1$ (reverse direction along $S$), $S$ is **never** strictly decreasing all the way to $f_{w_1}$: it always attains a genuine local minimum inside $S$ before leaving $S$ at $w_1$ (indeed, in Cases A/D at $P_2[i]$ where $P_2[i] < P_2[i-1]$, and in Cases B/C at $P_2[i]$ or $P_2[i_1]$ or $e_0$ with $P_2[\text{idx}] < P_2[\text{idx}+1]$ or inside $P_1$ before $f_{w_1}$).

3. **$W$–$W$ piece ($S = P = (e_0, \dots, e_{L-1})$ between $w_1, w_2 \in W$, no internal $V_2$):**
   - $(W^+, W^+)$: $f_{w_1}, f_{w_2} \in F_1^+ > E(H)$, so $\min(P)$ is a genuine local min inside $P$; if $w_1, w_2 \in B_a$ lie in the same block, Hypothesis 7 gives $\ge 2$ local mins inside $(f_{w_1}, P, f_{w_2})$.
   - $(W^-, W^+)$: by `split_no_inc`, $P$ is not strictly increasing ($L \ge 2$, $\exists j \in \{1,\dots,L-1\}$ with $e_{j-1} > e_j$). Since $f_{w_2} \in F_1^+ > E(H)$, $\min(e_j, \dots, e_{L-1}, f_{w_2})$ is a genuine local min in $\{e_1, \dots, e_{L-1}\}$ of $(P, f_{w_2})$.
   - $(W^-, W^-)$: if $w_1, w_2 \in B_a$ lie in the same block, Hypothesis 7 gives $\ge 1$ interior local min inside $P$.

**Step 2 (Stitching pieces $S_{j,1}\cdots S_{j,q_j}$ across internal $V_2$-vertices into $M_j$).**
Let $M = S_1 \cdots S_q$ ($q \ge 1$) be any maximal contiguous $H$-subpath of $C$, with outer adjacent edges $b_1, b_2 \in E(G_1) \cup F_1$, and let $\mathrm{Imin}_C(M)$ denote the set of edges in $E(M)$ that are genuine local minima of $C$.
- **If $q = 1$:** Step 1 directly gives:
  - if $b_1, b_2 \in E(G_1)$: $|\mathrm{Imin}_C(M)| \ge 2$, or ($|\mathrm{Imin}_C(M)| = 1$ with both ends of $M$ in $H^+ > E(G_1)$);
  - if $b_1 \in F_1^-, b_2 \in E(G_1)$: $|\mathrm{Imin}_C(M)| \ge 1$;
  - if $b_1 \in F_1^+, b_2 \in E(G_1)$: $|\mathrm{Imin}_C(M)| \ge 2$, or ($|\mathrm{Imin}_C(M)| = 1$ with $\text{end}(M) \in H^+ > E(G_1)$);
  - if $b_1, b_2 \in F_1^+$: $|\mathrm{Imin}_C(M)| \ge 1$ (and $\ge 2$ if $b_1, b_2$ meet at the same $a$);
  - if $b_1 \in F_1^-, b_2 \in F_1^+$: $|\mathrm{Imin}_C(M)| \ge 1$;
  - if $b_1, b_2 \in F_1^-$: $|\mathrm{Imin}_C(M)| \ge 1$ whenever $b_1, b_2$ meet at the same $a$.
- **If $q \ge 2$:** Let the internal $V_2$-junctions be $v_1, \dots, v_{q-1}$, with incident edge pairs $(e_{r,L}, e_{r,R}) \in E(S_r) \times E(S_{r+1})$ at $v_r$. As verified in Step 1, no $V_2$–$V_2$ or $V_2$–$W$ piece starting at $V_2$ can be strictly decreasing into $E(G_1)$ or $F_1^-$ (and if $r+1=q$ with $b_2 \in F_1^+ > E(H)$, any decreasing trail still hits a genuine local min of $C$ at or before the last edge $|S_q|-1$ against $b_2$); symmetrically, no $V_2$–$V_2$ or $W$–$V_2$ piece ending at $V_2$ can be strictly decreasing in the reverse direction into $E(G_1)$ or $F_1^-$ (and if $r=1$ with $b_1 \in F_1^+ > E(H)$, it turns up at or after index $0$ against $b_1$). Hence:
  - If $e_{r,L} > e_{r,R}$ for some $r$, the decreasing trail from $e_{r,R}$ turns up inside $S_{r+1}$ at a genuine local min $m_R$ of $C$ in $\{0, \dots, |S_{r+1}|-2\}$, except when $r+1 = q$ and $b_2 \in F_1^+$, where $m_R$ may occur at index $|S_q|-1$ (still a genuine local min of $C$ since $b_2 \in F_1^+ > E(H)$).
  - Symmetrically, if $e_{r,L} < e_{r,R}$ for some $r$, the decreasing trail going left from $e_{r,L}$ turns up inside $S_r$ at a genuine local min $m_L$ of $C$ in $\{1, \dots, |S_r|-1\}$, except when $r = 1$ and $b_1 \in F_1^+$, where $m_L$ may occur at index $0$ of $S_1$ (still a genuine local min of $C$ since $b_1 \in F_1^+ > E(H)$).
  - Now check $r=1$ and $r=q-1$:
    - If $e_{1,L} > e_{1,R}$, then $S_2$ gives $m_R \in \mathrm{Imin}_C(M)$. Moreover, if $b_1 \notin F_1^-$ ($S_1$ starts in $V_2$ or $W^+$), Step 1 guarantees an additional genuine local min in $S_1$ strictly before $e_{1,L}$ (in $\{0, \dots, |S_1|-2\}$, hence edge-disjoint from $S_2$), giving $|\mathrm{Imin}_C(M)| \ge 2$.
    - If $e_{r,L} < e_{r,R}$ for all $1 \le r \le q-1$, then $S_1$ gives $m_L \in \mathrm{Imin}_C(M) \cap E(S_1)$ (at index $\ge 1$, or index $0$ if $b_1 \in F_1^+$, hence strictly edge-disjoint from $S_q$ since $q \ge 2$); and if $b_2 \notin F_1^-$, $S_q$ additionally gives a genuine local min in $\{1, \dots, |S_q|-1\}$, so $|\mathrm{Imin}_C(M)| \ge 2$.
    - Otherwise $e_{1,L} < e_{1,R}$ and $\exists r \ge 2$ with $e_{r,L} > e_{r,R}$, giving $m_L \in E(S_1)$ and $m_R \in E(S_{r+1})$; because $r \ge 2 \implies r+1 \ge 3$, $S_1$ and $S_{r+1}$ are completely edge-disjoint pieces even if $m_L$ lies at index $0$ of $S_1$ or $m_R$ lies at index $|S_q|-1$ of $S_q$, so $|\mathrm{Imin}_C(M)| \ge 2$.
  Therefore, **for every $q \ge 2$**: $|\mathrm{Imin}_C(M)| \ge 2$ whenever neither $b_1$ nor $b_2$ is in $F_1^-$, and $|\mathrm{Imin}_C(M)| \ge 1$ unconditionally.

**Step 3 (Closing the global cycle $C$).**
- **Case $s = 1$** ($C = M_1 \cup T_1$ with $T_1 \subseteq E(G_1) \cup F_1$):
  - If $b_1, b_2 \in E(G_1)$: either $|\mathrm{Imin}_C(M_1)| \ge 2$, or ($q_1 = 1$, $|\mathrm{Imin}_C(M_1)| = 1$, and both ends of $M_1$ lie in $H^+ > E(G_1)$, so $\min(T_1) \in E(G_1)$ supplies a 2nd local min).
  - If $b_1 \in F_1, b_2 \in E(G_1)$: then $T_1 = (f_{w_1}, g_1, \dots, g_d)$ with $d \ge 1$ and $g_j \in E(G_1)$. If $w_1 \in W^-$, $f_{w_1} \in F_1^- < g_1, E(H)$ is 1 local min in $T_1$ and $|\mathrm{Imin}_C(M_1)| \ge 1$ gives a 2nd. If $w_1 \in W^+$, either $|\mathrm{Imin}_C(M_1)| \ge 2$ or ($|\mathrm{Imin}_C(M_1)| \ge 1$ and $\text{end}(M_1) \in H^+$, making $\min(g_1, \dots, g_d) \in E(G_1)$ a 2nd local min).
  - If $b_1, b_2 \in F_1$ and $E(T_1) \cap E(G_1) = \emptyset$: then $T_1 = (f_{w_1}, f_{w_2})$ at a single block vertex $a$ ($w_1, w_2 \in B_a$). For $(W^+, W^+)$, $|\mathrm{Imin}_C(M_1)| \ge 2$; for $(W^-, W^+)$ or $(W^-, W^-)$, $\min(f_{w_1}, f_{w_2}) \in F_1^-$ is 1 local min in $T_1$ and $|\mathrm{Imin}_C(M_1)| \ge 1$ gives a 2nd.
  - If $b_1, b_2 \in F_1$ and $T_1 = (f_{w_1}, g_1, \dots, g_d, f_{w_2})$ ($d \ge 1$): if $w_1, w_2 \in W^-$, both $f_{w_1}$ and $f_{w_2}$ are disjoint local mins in $T_1$; if $w_1 \in W^-, w_2 \in W^+$, $f_{w_1}$ is 1 local min and $|\mathrm{Imin}_C(M_1)| \ge 1$ gives a 2nd; if $w_1, w_2 \in W^+$, $\min(g_1, \dots, g_d) \in E(G_1)$ is 1 local min in $T_1$ and $|\mathrm{Imin}_C(M_1)| \ge 1$ gives a 2nd.
- **Case $s \ge 2$:** Every $T_j$ containing an $F_1^-$-edge has at least $1$ local min of $C$ inside $T_j$ (either $f_w \in F_1^-$ adjacent to $E(G_1)$, or $\min(f_{w_1}, f_{w_2}) \in F_1^-$ adjacent to $E(H)$). By Steps 1–2, every $M_j$ satisfies $|\mathrm{Imin}_C(M_j)| \ge 1$ *except possibly* a $q_j = 1$ $(W^-, W^-)$ piece. If such a $M_j$ occurs, its two distinct adjacent segments $T_{j-1}$ and $T_j$ ($s \ge 2$) both contain $F_1^-$-edges, giving $\ge 2$ local mins in $T_{j-1} \cup T_j$; otherwise $\sum_{j=1}^s |\mathrm{Imin}_C(M_j)| \ge s \ge 2$. $\square$

**Verified Applications of Candidate A:**
- `D4c + b(7)` (`8v, 9e`, [`p14d3_cut_verify_all.cpp`](p14d3_cut_verify_all.cpp)): `3/3` partitions exhaustively verified via `CandAChecker` (`CandA` sufficient condition); non-exhaustive sanity test passed `900/900` random adversarial $G_1$ graphs.
- `Synthetic D4a-like + b(9)` (`10v, 11e`, [`p14d3_cut_verify_all2.cpp`](p14d3_cut_verify_all2.cpp)): forced-split (`k=9, |W^-|=1, |W^+|=3`) passed `CandAChecker`; non-exhaustive sanity test passed `500/500` random adversarial $G_1$ graphs.
- `4d-i` base + $F_3$ in Gap 4 ([`p14d3_gap24_leftovers.cpp`](p14d3_gap24_leftovers.cpp)) — deterministic C++ check of exact `Lemma 3` / `CandAChecker` sufficient conditions over **all** enumerated planar chord sets × **all** non-crossing partitions (`AdvG1` = non-exhaustive sanity test of `100` random $G_1$ graphs on sampled cases `tot <= 10 || tot % 20 == 0`):
  - `4d-i + F3(4,4,3,3,3)` (`14v, 17e`, 32 chords): **exhaustive `(chord, partition)` sufficient-condition check** `414/414` (`L3=15, CandA=399, FAIL=0`); non-exhaustive random-$G_1$ sanity check `AdvG1=2900/2900`.
  - `4d-i + F3(4,4,3,3,3,3)` (`15v, 18e`, 72 chords): **exhaustive `(chord, partition)` sufficient-condition check** `1089/1089` (`L3=95, CandA=994, FAIL=0`); non-exhaustive random-$G_1$ sanity check `AdvG1=5900/5900`.

---

### 2.3 Black-Box No-Go Theorem (The Type-1–Type-2 Barrier)

**Theorem (Black-Box No-Go Theorem).** *Let $H \subseteq G$ be a subgraph with $G_1 = G - (V_0 \cup V_1)$, and suppose $H$ contains an edge $e = w v \in E(H)$ between a Type-1 vertex $w \in V_1$ (with external edge $f_w = \{w, a_w\} \in F_1$, $a_w \in V(G)\setminus V(H)$) and a Type-2 vertex $v \in V_2$.*
1. **Part (i) (Unmodified-$G_1$ Impossibility):** *No black-box extension scheme—one that accepts an arbitrary good edge-labeling $\lambda_1$ of an arbitrary planar girth-$\ge 5$ graph $G_1$ containing $a_w, v$, preserves the relative order of $\lambda_1$ on $E(G_1)$, and extends it to $E(G)$ using finitely many fixed insertion slots for $E(H) \cup F_1$ independent of the edges inside $G_1 \setminus \{a_w, v\}$—can guarantee goodness whenever $a_w$ and $v$ can be joined by a length-$3$ path in $G_1$ (which is planar and preserves girth $\ge 5$).*
2. **Part (ii) ($G_1$-Modification Obstruction):** *Any cut scheme that first inserts replacement edges $E_{\mathrm{rep}}$ on $V(G_1)$ to form $G'_1 = G_1 \cup E_{\mathrm{rep}}$ and inducts on $G'_1$ must ensure planarity of $G'_1$, girth $g(G'_1) \ge 5$ (forcing $\mathrm{dist}_{G_1}(u, x) \ge 4$ for every $\{u,x\} \in E_{\mathrm{rep}}$; in particular, adding the direct shortcut $a_w v$ creates a $C_4$ whenever $\mathrm{dist}_{G_1}(a_w, v) = 3$), and—if inducting strictly inside the $\delta \ge 3$ class—must also repair every vertex of $V_2$ whose degree dropped below $3$ in $G_1$.*

#### Complete Proof

**Proof of Part (i).** Suppose $G_1$ contains a path $P_1 = (a_w, x, y, v)$ of length $3$ with edges $g_1 = a_w x$, $g_2 = xy$, $g_3 = yv \in E(G_1)$. Because $w \notin V(G_1)$ and $\mathrm{dist}_{G_1}(a_w, v) = 3$ (the minimum legal distance between $a_w$ and $v$ in a girth-$\ge 5$ graph, since distances $1$ or $2$ create $C_3$ or $C_4$ with $a_w-w-v$), adding $P_1$ on the boundary of $G_1$ creates a legal planar girth-$\ge 5$ 5-cycle
$$C_5 = (f_w, wv, g_3, g_2, g_1).$$
Given any black-box scheme inserting $|E(H) \cup F_1|$ slots among the ranks of $E(G_1)$, pad $G_1$ with a large disjoint planar girth-$\ge 5$ component so $|E(G_1)|$ exceeds $3(|E(H) \cup F_1| + 1)$. By the Pigeonhole Principle, there exist three ranks $r_1 < r_2 < r_3$ of $\lambda_1$ lying in the **same** gap between consecutive slots of $E(H) \cup F_1$; hence in the extended global order $\lambda$, every edge of $E(H) \cup F_1$—and in particular both $f_w$ and $wv$—is either strictly below all three (`LOW`) or strictly above all three (`HIGH`) of $\{g_1, g_2, g_3\}$. (For any band-based scheme where $E(G_1)$ is a single contiguous interval, this holds immediately without padding.) Because $P_1$ is a path of length $3$, every permutation of $\{r_1, r_2, r_3\}$ on $(g_1, g_2, g_3)$ extends to a valid good labeling $\lambda_1$ of $G_1$. Choose the relative order of $(g_1, g_2, g_3)$ adversarially according to the signs of $(\lambda(f_w), \lambda(wv))$:
- **Case (`LOW`, `LOW`):** Set $g_1 < g_2 > g_3$ ($\Lambda$-shaped). Then $g_2 > g_1, g_3 > f_w, wv$, so none of $g_1, g_2, g_3$ is a local minimum of $C_5$, and $\max(f_w, wv)$ lies between $\min(f_w, wv)$ and $\{g_1, g_3\}$. Hence $\min(f_w, wv)$ is the **unique** local minimum of $C_5$.
- **Case (`LOW`, `HIGH`):** Set $g_1 < g_2 < g_3$ (strictly increasing). Then $f_w < g_1 < g_2 < g_3 < wv$, so $f_w$ is the **unique** local minimum of $C_5$.
- **Case (`HIGH`, `LOW`):** Set $g_1 > g_2 > g_3$ (strictly decreasing). Symmetrically, $wv < g_3 < g_2 < g_1 < f_w$, so $wv$ is the **unique** local minimum of $C_5$.
- **Case (`HIGH`, `HIGH`):** Set $g_1 > g_2 < g_3$ (V-shaped). Then $f_w, wv > g_1, g_3 > g_2$, so $g_2$ is the **unique** local minimum of $C_5$.

In all 4 cases, $C_5$ has exactly $1$ local minimum, contradicting goodness.

**Proof of Part (ii).** If $\{u, x\} \in E_{\mathrm{rep}}$ is added to $G_1$ and $\mathrm{dist}_{G_1}(u,x) \le 3$, then $G'_1 = G_1 \cup E_{\mathrm{rep}}$ contains a cycle of length $\le 4$, violating $g(G'_1) \ge 5$; thus $\mathrm{dist}_{G_1}(u,x) \ge 4$ is forced for every replacement edge. Specifically, inserting $\{a_w, v\}$ fails whenever $\mathrm{dist}_{G_1}(a_w, v) = 3$, precisely the configuration triggering Part (i). Moreover, $G'_1$ must remain planar, and any $v \in V_2$ with $\deg_G(v) \ge 3$ may have $\deg_{G_1}(v) \in \{1,2\}$ after removing $V_0 \cup V_1$, requiring degree repair if staying within $\delta \ge 3$. $\square$

**Empirical Confirmation (`sprint-p14-d3/`):**
- Unmodified-$G_1$ failures predicted by the No-Go Theorem:
  - [`p14d3_cut_test_candA.cpp`](p14d3_cut_test_candA.cpp): `C1 + {a(0,10)}` (#1, #2) FAIL; `Placement 2b` (`8v`, Type-1–Type-2 adjacent) FAIL.
  - [`p14d3_cut_verify_c1_r16b.cpp`](p14d3_cut_verify_c1_r16b.cpp): `C1` Fail #1 (`{0,10},{2,7}`) and Fail #2 (`{0,10},{2,7},{4,9}`) pass `500/500` **if and only if** regions $R_1, R_3$ are disconnected in $G_1$ (blocking $P_1$).
  - [`p14d3_gap24_4e_sep.cpp`](p14d3_gap24_4e_sep.cpp): all 8 failed chords of `4e-sub1` pass `500/500` when $R_3$ disconnects, and fail when $R_3$ connects (`allow_r3_conn=1`).
- $G_1 + E_{\mathrm{rep}}$ tests ([`p14d3_gap13_g1mod_test.cpp`](p14d3_gap13_g1mod_test.cpp), [`p14d3_gap13_extra.cpp`](p14d3_gap13_extra.cpp), [`p14d3_gap13_diag2.cpp`](p14d3_gap13_diag2.cpp), [`p14d3_gap13_g3_diag.cpp`](p14d3_gap13_g3_diag.cpp)):
  - Under **5-band** + $E_{\mathrm{rep}}$, all 7 tested dirty Gap 1 / Gap 3 configurations FAIL.
  - Under **6-band** + $E_{\mathrm{rep}}$, `1b`, `1a`, and `Gap 3 (2,3)` reach `500/500 PASS` with minimal $E_{\mathrm{rep}}$, whereas `1c` (`best_pen=1`), `1d` (`best_pen=2`), and `Gap 3 (0,1)` with 2-edge `rep` (`best_pen=1`) fail until a 4-edge `rep={5-6,7-6,9-6,12-6}` is added.

---

## 3. Complete Euler Form 2 Discharging Ledger

For any connected planar graph $G$ with $\delta(G) \ge 3$ (and 2-connected minimal counterexample), Euler's formula $n - m + f = 2$ yields **Euler Form 2**:
$$\sum_{v \in V(G)} (2 d(v) - 6) \;+\; \sum_{f \in F(G)} (d(f) - 6) \;=\; -12.$$
Assign initial charges $\mathrm{ch}_0(v) = 2d(v) - 6$ and $\mathrm{ch}_0(f) = d(f) - 6$.

### 3.1 Phase 0: Pre-Eliminated Reducible Configurations

Every configuration below has been exhaustively verified across all valid planar/girth-$\ge 5$ chord sets (with homomorphic vertex identifications checked where applicable). Unless otherwise noted, `L3` = Lemma 3, `L3B` = Edge-Split Lemma 3B, `L3C` = Lemma 3C, `CandA` = Candidate A.

#### A. `sprint-p14/` Baseline Configurations (Re-verified)

| Config | Description / Role | $(n, m)$ | Chords | Verified Result | Source Script |
|---|---|---:|---:|---|---|
| `R3` | $(3^5)$-5-face | $(5,5)$ | — | `1/1 L3` | [`lemma3_tester.cpp`](../sprint-p14/lemma3_tester.cpp) |
| `R7` | Two $(4,3^4)$-5-faces sharing $(4,3)$-edge | $(8,9)$ | 2 | `6/6 L3` | [`lemma3_tester.cpp`](../sprint-p14/lemma3_tester.cpp) |
| `T4` | Two $(4,4,3,3,3)$-5-faces sharing $(4,4)$-edge | $(8,9)$ | 2 | `6/6 L3` | [`lemma3_t4.cpp`](../sprint-p14/lemma3_t4.cpp) |
| `Bottleneck 2b` | Two $(4,3^4)$-5-faces sharing opposite 4-vtx ($t_1(v_4) \le 1$) | $(9,10)$ | 5 | `50/50 L3B` (`300/300` adv) | [`test_lemma3b.cpp`](../sprint-p14/test_lemma3b.cpp) |
| `B1` | $5$-vertex with three consecutive $(5,3^4)$-5-faces ($t_1(v_5) \le 2$) | $(11,13)$ | 7 | `40/40 L3` | [`lemma3_tester.cpp`](../sprint-p14/lemma3_tester.cpp) |
| `B1-6v` | $6$-vertex with four consecutive $(6,3^4)$-5-faces ($t_1(v_6) \le 4$) | $(14,17)$ | 29 | `700/700 L3` | [`test_wave7_batch3.cpp`](../sprint-p14/test_wave7_batch3.cpp) |
| `(3^6)` | $(3^6)$-6-face | $(6,6)$ | 1 | `4/4 L3` | [`test_wave4_configs.cpp`](../sprint-p14/test_wave4_configs.cpp) |
| `(3^7)` | $(3^7)$-7-face | $(7,7)$ | 1 | `8/8 L3` | [`test_wave4_configs.cpp`](../sprint-p14/test_wave4_configs.cpp) |
| `R8 Subcase A / B` | $(4,3^4)$ + $(4,4,3,3,3)$ variants | $10 / 11$ | — | A: `6/6, 8/8`; B: `3/3, 8/8 L3` | [`lemma3_verify_r8.cpp`](../sprint-p14/lemma3_verify_r8.cpp) |
| `R16a Sea 2` | Needy $(4,3^4)$ boundary variant | $(9,10)$ | 5 | `31/31` (`30 L3 + 1 L3C`, `500/500` adv) | [`test_lemma3c.cpp`](../sprint-p14/test_lemma3c.cpp) |
| `Config C (R11)` | Sea configuration | $(11,13)$ | 11 | `93/93` | [`test_wave4_batch2.cpp`](../sprint-p14/test_wave4_batch2.cpp) |
| `Config D (R12)` | Sea configuration | $(11,13)$ | 15 | `129/129` | [`test_wave4_batch2.cpp`](../sprint-p14/test_wave4_batch2.cpp) |
| `Config E (R13)` | Sea configuration | $(10,12)$ | 4 | `26/26` | [`test_wave4_batch2.cpp`](../sprint-p14/test_wave4_batch2.cpp) |
| `H12` / `H12-6face-side` | Full neutral 5-face ring / side 6-face | $(12,15)/(13,16)$ | $10 / 23$ | `106/106`, `287/287` | [`verify_h12_lemma3.cpp`](../sprint-p14/verify_h12_lemma3.cpp), [`test_wave4_h12_h16_variants.cpp`](../sprint-p14/test_wave4_h12_h16_variants.cpp) |
| `H16` / `H16-6face` | Full neutral 5-face ring / 6-face variant | $(16,21)/(17,22)$ | $42 / 86$ | `598/598`, `1565/1565` | [`verify_h16_lemma3.cpp`](../sprint-p14/verify_h16_lemma3.cpp), [`test_wave4_h12_h16_variants.cpp`](../sprint-p14/test_wave4_h12_h16_variants.cpp) |
| `R18` / `R18-6` | Neutral/relay configurations | $(10,12)/(11,13)$ | $4 / 8$ | `26/26`, `73/73` (`69 L3 + 4 L3C`) | [`test_wave6_r18_and_h16var.cpp`](../sprint-p14/test_wave6_r18_and_h16var.cpp), [`verify_wave7_allchords.cpp`](../sprint-p14/verify_wave7_allchords.cpp) |
| `R19` | Sea configuration | $(12,15)$ | 9 | `77/77` | [`test_wave7_batch2.cpp`](../sprint-p14/test_wave7_batch2.cpp) |
| `R20a / R20b / R20c` | Neutral/relay configurations | $(12,14)$ | $23/19/33$ | `244/244`, `249/249` (`245 L3 + 4 L3B`), `329/329` | [`verify_wave7_allchords.cpp`](../sprint-p14/verify_wave7_allchords.cpp) |
| `C3` | $F_{\text{opp}}=(4,4,4,3,3) + E_1=(4,4,3,3,3)$ variant | $(11,13)$ | 15 | `161/161` (`159 L3 + 2 L3C`) | [`test_wave7_batch3.cpp`](../sprint-p14/test_wave7_batch3.cpp) |
| `Config A` | Relay configuration | $(11,13)$ | 7 | `118/118` (`114 L3 + 4 L3C`) | [`test_wave7_residuals.cpp`](../sprint-p14/test_wave7_residuals.cpp) |
| `Crowded (4,3,4,3,3,3)` | Crowded 6-face at 3-vertex | $(11,13)$ | 8 | `73/73` (`69 L3 + 4 L3C`) | [`test_wave7_residuals.cpp`](../sprint-p14/test_wave7_residuals.cpp) |

#### B. Newly Closed `sprint-p14-d3/` Configurations (All Chord Sets, `FAIL=0`)

1. **Ledger & Baseline Closures ([`p14d3_ledger_*.cpp`](./), [`p14d3_cut_r16b_extra.cpp`](p14d3_cut_r16b_extra.cpp)):**

| Config | $(n,m)$ | Chords | Total Cases | Breakdown | Source Script |
|---|---:|---:|---:|---|---|
| `B1-strong` (5-vertex with 3 `(5,3^4)`-faces $f_1, f_2, f_4$: two adjacent + one non-adjacent; $t_1(v_5) \le 2$) | $(12,14)$ | 14 | `380/380` | `L3=370, L3C=10` | [`p14d3_ledger_check_b1strong.cpp`](p14d3_ledger_check_b1strong.cpp) |
| `R16b` (pure 1-island, all chords) | $(10,11)$ | 12 | `135/135` | `L3=133, L3C=2` | [`p14d3_ledger_check_gaps.cpp`](p14d3_ledger_check_gaps.cpp) |
| `R16b` Emb A (`deg=3`, Case A Reg0 / Case B Reg1) | — | — | `14/14`, `25/25` | `L3_SAT` (plus CandA SAT `{4,8}`, `{4,8},{1,5}`) | [`p14d3_cut_r16b_extra.cpp`](p14d3_cut_r16b_extra.cpp), [`p14d3_cut_test_candA.cpp`](p14d3_cut_test_candA.cpp) |
| `R17` | $(10,11)$ | 9 | `84/84` | `L3=82, L3C=2` | [`p14d3_ledger_check_gaps.cpp`](p14d3_ledger_check_gaps.cpp) |
| `H12-6face-end` | $(13,16)$ | 23 | `300/300` | `L3=292, L3C=8` | [`p14d3_ledger_check_gaps.cpp`](p14d3_ledger_check_gaps.cpp) |
| `A2a` | $(14,17)$ | 51 | `1005/1005` | `L3=995, L3B=2, L3C=8` | [`p14d3_ledger_check_gaps.cpp`](p14d3_ledger_check_gaps.cpp) |
| `Crowded (4,4,3,4,3) + two (4,3^4) + (4,4,3,3,3)` | $(13,16)$ | 20 | `269/269` | `L3=266, L3B=2, L3C=1` | [`p14d3_ledger_check_gaps.cpp`](p14d3_ledger_check_gaps.cpp) |
| `(3^8)`-8-face | $(8,8)$ | 5 | `21/21` | `L3=21` | [`p14d3_ledger_check_gaps.cpp`](p14d3_ledger_check_gaps.cpp) |
| `(3^9)`-9-face | $(9,9)$ | 10 | `58/58` | `L3=58` | [`p14d3_ledger_check_gaps.cpp`](p14d3_ledger_check_gaps.cpp) |
| `(3^{10})`-10-face | $(10,10)$ | 16 | `151/151` | `L3=151` | [`p14d3_ledger_check_gaps2.cpp`](p14d3_ledger_check_gaps2.cpp) |
| `(3^{11})`-11-face | $(11,11)$ | 34 | `397/397` | `L3=397` | [`p14d3_ledger_check_gaps2.cpp`](p14d3_ledger_check_gaps2.cpp) |
| `(4,3^4)` adj `(4,3^6)`-7-face at $v_4$ | $(10,11)$ | 8 | `77/77` | `L3=76, L3C=1` | [`p14d3_ledger_check_gaps3.cpp`](p14d3_ledger_check_gaps3.cpp) |
| `(4,3^4)` opp `(4,3^6)`-7-face at $v_4$ | $(11,12)$ | 25 | `331/331` | `L3=325, L3C=6` | [`p14d3_ledger_check_gaps3.cpp`](p14d3_ledger_check_gaps3.cpp) |
| `C1 + P2` on `(0,7)` (`C1` eliminated) | $(14,17)$ | 46 | `845/845` | `L3=839, L3B=2, L3C=4` | [`p14d3_ledger_test_c1_p2.cpp`](p14d3_ledger_test_c1_p2.cpp) |
| `C1 + P2` on `(1,5)` (`C1` eliminated) | $(14,17)$ | 49 | `1049/1049` | `L3=1033, L3B=1, L3C=15` | [`p14d3_ledger_test_c1_p2.cpp`](p14d3_ledger_test_c1_p2.cpp) |

2. **Gap 1 & Gap 3 Closures ([`p14d3_gap13_*.cpp`](./)):**

| Config | $(n,m)$ | Chords | Total Cases | Breakdown | Source Script |
|---|---:|---:|---:|---|---|
| `1a-homo (8=11, d8=4, d9=3, d10=3)` | $(11,15)$ | 2 | `13/13` | `L3=11, L3B=1, L3C=1` | [`p14d3_gap13_explore.cpp`](p14d3_gap13_explore.cpp) |
| `1a: F1+F2 + FL(4,3,4,4,3) + F78(4,4,3,3,3)` | $(13,16)$ | 20 | `269/269` | `L3=266, L3C=3` | [`p14d3_gap13_ring_allchords.cpp`](p14d3_gap13_ring_allchords.cpp) |
| `1b-homo (8=11, d0=4, d5=4, d8=4)` | $(11,15)$ | 2 | `18/18` | `L3=18` | [`p14d3_gap13_explore.cpp`](p14d3_gap13_explore.cpp) |
| `1b-homo (9=10)` | $(11,15)$ | 2 | `9/9` | `L3=8, L3B=1` | [`p14d3_gap13_verify_clean.cpp`](p14d3_gap13_verify_clean.cpp) |
| `1b: H_18` | — | 11 | `73/73` | `L3=73` | [`p14d3_gap13_ring_allchords.cpp`](p14d3_gap13_ring_allchords.cpp) |
| `1b: H_20` (1 clean neutral ring) | $(20,27)$ | 130 (cap 500) | `2606/2606` | `L3=2606` (`base=1058/1058`) | [`p14d3_gap13_verify_clean.cpp`](p14d3_gap13_verify_clean.cpp), [`p14d3_gap13_h20_test.cpp`](p14d3_gap13_h20_test.cpp) |
| `1c: H_18` | — | 10 | `60/60` | `L3=60` | [`p14d3_gap13_ring_allchords.cpp`](p14d3_gap13_ring_allchords.cpp) |
| `1c: H_20` (1 clean neutral ring) | $(20,27)$ | 113 | `2375/2375` | `L3=2375` (`base=1055/1055`) | [`p14d3_gap13_verify_clean.cpp`](p14d3_gap13_verify_clean.cpp), [`p14d3_gap13_h20_test.cpp`](p14d3_gap13_h20_test.cpp) |
| `1d: H_18` | — | 11 | `73/73` | `L3=73` | [`p14d3_gap13_ring_allchords.cpp`](p14d3_gap13_ring_allchords.cpp) |
| `1d: H_20` (UNIQUE neutral 5-face ring!) | $(20,27)$ | 103 | `2400/2400` | `L3=2400` (`base=1058/1058`, `0` dirty) | [`p14d3_gap13_verify_clean.cpp`](p14d3_gap13_verify_clean.cpp), [`p14d3_gap13_h20_test.cpp`](p14d3_gap13_h20_test.cpp) |
| `Gap 3: B on (2,3), N2,N3=(4,3^5)-6-faces` | $(17,21)$ | 175 | `4013/4013` | `L3=4013` (`base=1444/1444`) | [`p14d3_gap13_verify_clean.cpp`](p14d3_gap13_verify_clean.cpp), [`p14d3_gap13_h20_test.cpp`](p14d3_gap13_h20_test.cpp) |
| `Gap 3: B on (0,1), N1=(4,3^5)-6-face, N2..N4=(4,3,4,3,3)` | $n=15$ | 45 | `576/576` | `L3=576` | [`p14d3_gap13_complete_audit.cpp`](p14d3_gap13_complete_audit.cpp) |
| `Gap 3: B on (1,2), N2=(4,3^5)-6-face, N1,N3,N4=(4,3,4,3,3)` | $n=16$ | 101 | `1538/1538` | `L3=1538` | [`p14d3_gap13_complete_audit.cpp`](p14d3_gap13_complete_audit.cpp) |

3. **Gap 2 & Gap 4 Closures ([`p14d3_gap24_gap2.cpp`](p14d3_gap24_gap2.cpp), [`p14d3_gap24_gap4.cpp`](p14d3_gap24_gap4.cpp), [`p14d3_gap24_leftovers.cpp`](p14d3_gap24_leftovers.cpp)):**
   Automated `check_homomorphic_ids` confirmed **0 single-vertex boundary identifications possible** (`deg_G[u] == deg_G[v]` and `deg_H[u] + deg_H[v] <= deg_G[u]` at `dist[u][v] >= 5`) across every Gap 2 and Gap 4 configuration below; note this check does not automatically rule out annular/tubular boundary-edge overlapping folds (`deg_H(u) + deg_H(v) - 1 <= deg_G(u)`). Note also that the Gap 4 (`4a–4e`) tests below cover all **neutral** `(4,4,3,3,3)` and `(4,4,3,3,3,3)` `(4,4)`-neighbors (and shared `deg(14)=4` in `4c-iii/iv`); the unverified branch where the `(4,4)`-neighbor of `4a, 4b, 4d-i, 4d-ii, 4e-sub1, 4e-relay01` is a **positive 5-face** (`(4,4,4,3,3)`, `(4,4,3,4,3)`, `(5^+,4,...)`) introducing Type-1–Type-2 adjacency (or `deg(15)>=4` on `F_6` / `deg(16)>=4` / 6-face on `F_5` in `4c`) remains open in Section 4.

| Family / Config | $(n,m)$ | Chords | Total Cases | Breakdown | Source Script |
|---|---:|---:|---:|---|---|
| `G2-1a` | $(16,21)$ | 42 | `598/598` | `L3=598` | [`p14d3_gap24_gap2.cpp`](p14d3_gap24_gap2.cpp) |
| `G2-1b` | $(17,22)$ | 86 | `1565/1565` | `L3=1565` | [`p14d3_gap24_gap2.cpp`](p14d3_gap24_gap2.cpp) |
| `G2-1c` | $(17,22)$ | 86 | `1565/1565` | `L3=1565` | [`p14d3_gap24_gap2.cpp`](p14d3_gap24_gap2.cpp) |
| `G2-1d` | $(18,23)$ | 171 | `4113/4113` | `L3=4113` | [`p14d3_gap24_gap2.cpp`](p14d3_gap24_gap2.cpp) |
| `G2-1e` | $(18,23)$ | 171 | `4113/4113` | `L3=4113` | [`p14d3_gap24_gap2.cpp`](p14d3_gap24_gap2.cpp) |
| `G2-1f` | $(19,24)$ | 345 | `10867/10867` | `L3=10867` | [`p14d3_gap24_gap2.cpp`](p14d3_gap24_gap2.cpp) |
| `G2-1g` | $(18,23)$ | 125 | `2555/2555` | `L3=2555` | [`p14d3_gap24_gap2.cpp`](p14d3_gap24_gap2.cpp) |
| `G2-1h` | $(19,24)$ | 247 | `6531/6531` | `L3=6531` | [`p14d3_gap24_gap2.cpp`](p14d3_gap24_gap2.cpp) |
| `G2-2a` | $(13,16)$ | 15 | `244/244` | `L3=244` | [`p14d3_gap24_gap2.cpp`](p14d3_gap24_gap2.cpp) |
| `G2-2b` | $(11,13)$ | 7 | `102/102` | `L3=100, L3B=2` | [`p14d3_gap24_gap2.cpp`](p14d3_gap24_gap2.cpp) |
| `G2-3a` | $(18,24)$ | 83 | `1452/1452` | `L3=1452` | [`p14d3_gap24_gap2.cpp`](p14d3_gap24_gap2.cpp) |
| `G2-3b` | $(20,27)$ | 165 | `3611/3611` | `L3=3611` | [`p14d3_gap24_gap2.cpp`](p14d3_gap24_gap2.cpp) |
| `4a-i / 4a-ii / 4a-iii` | $(16,20)/(17,21)/(17,21)$ | $77/163/204$ | `1827 / 4764 / 6966` | `100% L3` (`FAIL=0`) | [`p14d3_gap24_gap4.cpp`](p14d3_gap24_gap4.cpp) |
| `4b-i / 4b-ii` | $(14,17)/(15,18)$ | $51/111$ | `1005 / 2774` | `4b-i`: `L3=995, L3B=10`; `4b-ii`: `L3=2711, L3B=10, L3C=53` | [`p14d3_gap24_gap4.cpp`](p14d3_gap24_gap4.cpp) |
| `4c-i / 4c-ii / 4c-iii` | $(16,20)/(17,21)/(18,23)$ | $75/236/186$ | `1812 / 7365 / 4784` | `100% L3` (`FAIL=0`) | [`p14d3_gap24_gap4.cpp`](p14d3_gap24_gap4.cpp) |
| `4c-iv` | $(19,24)$ | 374 | `12080/12080` | `L3=12080` | [`p14d3_gap24_leftovers.cpp`](p14d3_gap24_leftovers.cpp) |
| `4d-i + F3(4,4,3,3,3)` (closes `4d-i` base) | $(14,17)$ | 32 | `414/414` (exhaustive chords×parts) | `L3=15, CandA=399` (random-$G_1$ sanity check `AdvG1=2900/2900`) | [`p14d3_gap24_leftovers.cpp`](p14d3_gap24_leftovers.cpp) |
| `4d-i + F3(4,4,3,3,3,3)` (closes `4d-i` base) | $(15,18)$ | 72 | `1089/1089` (exhaustive chords×parts) | `L3=95, CandA=994` (random-$G_1$ sanity check `AdvG1=5900/5900`) | [`p14d3_gap24_leftovers.cpp`](p14d3_gap24_leftovers.cpp) |
| `4d-ii / 4d-ii-6` | $(14,17)/(15,18)$ | $51/103$ | `1095 / 2987` | `L3=1073, L3B=22`; `L3=2944, L3B=43` | [`p14d3_gap24_gap4.cpp`](p14d3_gap24_gap4.cpp) |
| `4e-sub1 + F5(4,4,3,3,3)` (closes `4e-sub1` base) | $(16,20)$ | 73 | `2425/2425` | `L3=2396, L3B=3, L3C=26` | [`p14d3_gap24_leftovers.cpp`](p14d3_gap24_leftovers.cpp) |
| `4e-sub1 + F5(4,4,3,3,3,3)` (closes `4e-sub1` base) | $(17,21)$ | 173 | `6774/6774` | `L3=6693, L3B=8, L3C=73` | [`p14d3_gap24_leftovers.cpp`](p14d3_gap24_leftovers.cpp) |
| `4e-relay01-a / b / c` | $(16,20)/(17,21)/(18,23)$ | $86/192/136$ | `2273 / 6329 / 4094` | `a`: `L3=2238, L3B=35`; `b`: `L3=6179, L3B=60, L3C=90`; `c`: `L3=4094` | [`p14d3_gap24_gap4.cpp`](p14d3_gap24_gap4.cpp) |

---

### 3.2 Phase 1: Vertex Discharging Rules (V1 & V2 with $7^+$-Face Refinement)

For a vertex $v \in V(G)$ of degree $d = d(v) \ge 3$, let:
- $n_5(v)$ = number of incident 5-faces on $v$,
- $n_6(v)$ = number of incident 6-faces on $v$,
- $n_{7+}(v)$ = number of incident $7^+$-faces on $v$ ($n_5(v) + n_6(v) + n_{7+}(v) = d(v)$ since $g(G) \ge 5$),
- $t_1(v)$ = number of incident light $(d(v), 3^4)$-5-faces on $v$ (so $t_1(v) \le n_5(v)$).

Known Phase-0 bounds give:
- $d=3$: $t_1(v) = 0$.
- $d=4$: $t_1(v) \le 1$ (since adjacent $(4,3^4)$-faces are killed by `R7`, and opposite $(4,3^4)$-faces by `Bottleneck 2b`).
- $d=5$: $t_1(v) \le 2$ (because any $\ge 3$ `(5,3^4)`-faces at a 5-vertex contain either $3$ consecutive (`B1`, `40/40`) or $2$ adjacent plus $1$ non-adjacent (`B1-strong` $f_1, f_2, f_4$, `380/380`)).
- $d=6$: $t_1(v) \le 4$ (4 consecutive forbidden by `B1-6v`).
- $d \ge 7$: $t_1(v) \le d$.

**Phase 1 Rules:**
- **Rule V0 ($d=3$):** Sends $0$ everywhere; $\mathrm{ch}_1(v) = \mathrm{ch}_0(v) = 0$.
- **Rule V1 ($d=4$, $\mathrm{ch}_0(v) = 2$):**
  1. Sends $+1/2$ to every incident 5-face ($n_5(v)$ in total).
  2. If $n_5(v) \le 3$ and $t_1(v) = 1$: sends an extra $+1/2$ to its unique incident $(4,3^4)$-5-face (total $+1$ to that face).
  3. **($7^+$-Face Refinement):** Whenever $v$ is incident to a $(4,3^6)$-7-face (note by [`p14d3_ledger_check_gaps3.cpp`](p14d3_ledger_check_gaps3.cpp), `(4,3^4)` cannot lie adjacent OR opposite to `(4,3^6)` at $v_4$, forcing $t_1(v) = 0$!), $v$ sends $+1/2$ to **every** incident $7^+$-face as well (indeed, whenever $t_1(v) = 0$, $n_5(v) + n_{7+}(v) \le 4$, so sending $+1/2$ to every incident 5-face and every incident $7^+$-face leaves $\mathrm{ch}_1(v) = 2 - \frac{1}{2}(n_5(v) + n_{7+}(v)) \ge 0$).
- **Rule V2 ($d \ge 5$, $\mathrm{ch}_0(v) = 2d - 6$):**
  1. Sends $+1$ to each incident $(d, 3^4)$-5-face ($t_1(v)$ faces) and $+1/2$ to every other incident 5-face ($n_5(v) - t_1(v)$ faces).
  2. **($7^+$-Face Refinement):** Sends $+1/2$ to every incident $7^+$-face ($n_{7+}(v)$ faces).
  3. Let the remaining surplus be
     $$s'(v) \;:=\; (2d - 6) - t_1(v) - \frac{n_5(v) - t_1(v)}{2} - \frac{n_{7+}(v)}{2} \;=\; (2d - 6) - \frac{n_5(v) + t_1(v) + n_{7+}(v)}{2}.$$
     Splits $s'(v)$ equally across all $d(v)$ incident faces, giving an extra $+s'(v)/d(v)$ to each incident face.

#### Phase 1 Vertex & Face Charge Verification (`p14d3_ledger_audit.py` + Refinement)

1. **Vertex Phase-1 Non-Negativity ($\mathrm{ch}_1(v) \ge 0$ for all $v$):**
   - For $d=3$: $\mathrm{ch}_1(v) = 0$.
   - For $d=4$:
     - If $t_1(v) = 1$: $n_{7+}(v)$ receives $0$ from V1(3) (and no incident 7-face can be $(4,3^6)$ by `gaps3`). For $n_5=4$, $\mathrm{ch}_1(v) = 0$; for $n_5 \le 3$, extra $+1/2$ goes to $(4,3^4)$, leaving $\mathrm{ch}_1(v) = 2 - \frac{n_5+1}{2} \ge 0$.
     - If $t_1(v) = 0$: $\mathrm{ch}_1(v) = 2 - \frac{n_5 + n_{7+}}{2} \ge 0$ (and $\ge 1/2$ whenever $n_6(v) \ge 1$).
   - For $d \ge 5$: Since $n_5 + n_{7+} \le d$ and $t_1 \le \min(n_5, t_{1,\max}(d))$:
     - $d=5$ ($t_{1,\max}=2$): $s'(v) \ge 4 - \frac{5 + 2}{2} = 1/2$ (worst case $n_5+n_{7+}=5, t_1=2$), so bonus per face $\ge +1/10$.
     - $d=6$ ($t_{1,\max}=4$): $s'(v) \ge 6 - \frac{6 + 4}{2} = 1$, bonus per face $\ge +1/6$.
     - $d=7$ ($t_{1,\max}=7$): $s'(v) \ge 8 - \frac{7 + 7}{2} = 1$, bonus per face $\ge +1/7$.
     - $d \ge 8$: $s'(v) \ge (2d - 6) - d = d - 6 \ge 2$, bonus per face $\ge (d-6)/d \ge +1/4$.
     (Note: Because $n_5(v) + n_{7+}(v) \le d$—the same upper bound used when $n_{7+}(v) = 0$ in `p14d3_ledger_audit.py`—the minimum surplus $s'(v)$ and minimum bonus per face $+1/10, +1/6, +1/7, +1/4$ match the baseline [`p14d3_ledger_audit.py`](p14d3_ledger_audit.py#L49-L83) values *identically*, while guaranteeing $+1/2$ extra to every incident $7^+$-face!)

2. **Face Phase-1 Classification ([`p14d3_ledger_audit.py`](p14d3_ledger_audit.py#L85-L200)):**
   - **5-faces (all 377 dihedral degree patterns over $\{3,4,5,6,7^+\}$ exhaustively checked):**
     - **Negative ($\mathrm{ch}_1 < 0$):**
       - $(3^5)$: $\mathrm{ch}_1 = -1$ (eliminated by `R3`).
       - Needy $(4,3^4)$ with $n_5(v_4) = 4$: receives only $+1/2$ from $v_4$, so $\mathrm{ch}_1(F) = -1 + 1/2 = -1/2$. (If $n_5(v_4) \le 3$, receives $1/2 + 1/2 = 1$, so $\mathrm{ch}_1 = 0$.)
     - **Neutral ($\mathrm{ch}_1 = 0$):** $(4,3^4)$ with $n_5(v_4) \le 3$; $(4,4,3,3,3)$; and $(4,3,4,3,3)$.
     - **Low-Positive ($0 < \mathrm{ch}_1 < 1/2$):** $(5,3^4)$ (`+1/10`), $(6,3^4)$ (`+1/6`), $(7^+,3^4)$ (`+1/7`); $(5,4,3,3,3)$ & $(5,3,4,3,3)$ (`+1/10`); $(6,4,3,3,3)$ & $(6,3,4,3,3)$ (`+1/6`); $(7^+,4,3,3,3)$ & $(7^+,3,4,3,3)$ (`+1/7`); and $(5^+,5^+,3^3)$ (`+1/5` to `+1/3`).
     - **Positive ($\mathrm{ch}_1 \ge +1/2$):** All remaining 5-face patterns (including $(4,4,4,3,3)$, $(4,4,3,4,3)$, $(4,4,4,4^+,3)$, and all faces with $\ge 3$ vertices of degree $\ge 4$ or $\ge 2$ vertices with one $\ge 5$ and another $\ge 4$).
   - **6-faces (all 92 dihedral $(3,4,5^+)$-patterns exhaustively checked):**
     - $\mathrm{ch}_0(f) = 0$.
     - $(3^6)$: eliminated by `(3^6)` (`4/4 L3`).
     - $(4^k, 3^{6-k})$ ($k \ge 1$, no $5^+$-vertex): $\mathrm{ch}_1(f) = 0$ (neutral).
     - Any 6-face with $\ge 1$ $5^+$-vertex: $\mathrm{ch}_1(f) \ge +1/10$ (positive).
   - **$7^+$-faces ($d(f) \ge 7$):**
     - $(3^7)$–$(3^{11})$ are all Phase-0 eliminated (`R3-7`, `(3^8)`–`(3^{11})`).
     - $(4,3^6)$-7-face: $\mathrm{ch}_0 = +1$, receives $+1/2$ from its unique 4-vertex (via V1(3) + `gaps3`), so $\mathrm{ch}_1((4,3^6)) \ge 3/2$.
     - All other 7-faces with $\ge 1$ $5^+$-vertex or $\ge 2$ $4^+$-vertices: $\mathrm{ch}_1(f) \ge +1 + \text{bonus} \ge 1$.
     - All $8^+$-faces: $\mathrm{ch}_1(f) \ge d(f) - 6 \ge +2$.

3. **LP Conservation Barrier on Low-Surplus $(5,4,3,3,3)$ ([`p14d3_ledger_audit.py`](p14d3_ledger_audit.py#L201-L226)):**
   In a local configuration with a $5$-vertex $v_5$ incident to two $(5,3^4)$-faces $A_1, A_2$ and three $(5,4,3,3,3)$-faces $B_1, B_2, B_3$, where each $B_i$ abuts a 4-vertex $u_i$ shared with two $(4,3,4,3,3)$-faces and a needy $(4,3^4)$-face $F_i$, linear conservation gives:
   - $2a + 3b \le 4$ ($a \ge 1 \implies b \le 2/3$),
   - $c + d + 2e \le 2$ ($e \ge 1/2 \implies c + d \le 1$),
   - total available $b + c + d \le 5/3 < 2$, leaving an **unavoidable deficit of $1/3$ per $(B_i, F_i)$ pair** under *any* static LP rebalancing without structural cut elimination (`Gap 3`).

---

### 3.3 Phase 2: Face-to-Face Transfers & Case Analysis

**Phase 2 Transfer Rules:**
Every needy $(4,3^4)$-5-face $F = (v_0, v_1, v_2, v_3, v_4)$ with $\deg(v_0)=4, n_5(v_0)=4$ ($\mathrm{ch}_1(F) = -1/2$) is surrounded by 5 adjacent faces: $E_1$ across $(v_0,v_1)$, $E_2$ across $(v_4,v_0)$, $E_3$ across $(v_1,v_2)$, $E_4$ across $(v_2,v_3)$, and $E_5$ across $(v_3,v_4)$, plus $F_{\text{opp}}$ at $v_0$. (Because $n_5(v_0) = 4$, $E_1, E_2, F_{\text{opp}}$ are all 5-faces; neither $E_1$ nor $E_2$ is $(4,3^4)$ by `R7`; $F_{\text{opp}} \neq (4,3^4)$ by `Bottleneck 2b`.)
- **Rule F1 ($7^+$-Face $(3,3)$-Transfer):** Every $7^+$-face sends $+1/2$ across each incident $(3,3)$-edge to any adjacent needy $(4,3^4)$-5-face.
- **Rule F2 (Positive 5/6-Face Direct & `(4,4)`-Relay Transfer):** Every positive 5-face or 6-face ($\mathrm{ch}_1 > 0$) distributes its Phase-1 surplus to adjacent needy $(4,3^4)$-5-faces (either directly across a shared edge, or via a $(4,4,3,3,3)$-face $E_1/E_2$ relaying $+1/2$ from $F_{\text{opp}}$ across the shared `(4,4)`-edge, noting $F_{\text{opp}} \neq (4,4,3,3,3)$ by `T4`).

**Complete Case Analysis of $\mathrm{ch}_2$:**

1. **Vertices ($v \in V(G)$):** Phase 2 modifies only face charges, so $\mathrm{ch}_2(v) = \mathrm{ch}_1(v) \ge 0$ for all $v$.
2. **$7^+$-Faces ($d(f) \ge 7$):**
   - Assume consecutive $(3,3)$-edges of $f$ do not both border needy $(4,3^4)$-5-faces: two consecutive $(3,3)$-edges $(v_0,v_1), (v_1,v_2)$ on $f$ bordering needy $(4,3^4)$-faces $P_1, P_2$ share the third edge $(v_1, x)$ of the 3-vertex $v_1$; $\deg(x) = 4$ is already eliminated by `R7`, leaving only $\deg(x) = 3$, which is a `(3,3)`-adjacent needy `(4,3^4)` pair (**Gap 1**).
   - If $d(f) = 7$: $(3^7)$ is eliminated (`R3-7`). If $f = (4,3^6)$, at most $3$ mutually non-adjacent $(3,3)$-edges border needy $(4,3^4)$-faces, costing $\le 3 \times \frac{1}{2} = 3/2 \le \mathrm{ch}_1((4,3^6))$ (using V1(3) + `gaps3`: `77/77` adj, `331/331` opp). If $f = (5^+, 3^6)$ (only one $4^+$-vertex, of degree $\ge 5$), at most $3$ mutually non-adjacent $(3,3)$-edges exist, costing $\le 3/2$, while Rule V2 sends $\ge 1/2 + 1/10$ to $f$, giving $\mathrm{ch}_1(f) \ge 1 + 1/2 + 1/10 = 8/5 > 3/2$. If $f$ has $\ge 2$ $4^+$-vertices, at most $2$ mutually non-adjacent $(3,3)$-edges exist, costing $\le 1 \le \mathrm{ch}_0(f) \le \mathrm{ch}_1(f)$.
   - If $8 \le d(f) \le 11$: $(3^8)$–$(3^{11})$ are pre-eliminated (`21/21`, `58/58`, `151/151`, `397/397`). At most $\lfloor d/2 \rfloor$ non-adjacent $(3,3)$-edges border needy $(4,3^4)$-faces, costing $\frac{1}{2}\lfloor d/2 \rfloor \le d - 6 = \mathrm{ch}_0(f) \le \mathrm{ch}_1(f)$ (specifically: $2 \le 2$ for $d=8$; $2 \le 3$ for $d=9$; $2.5 \le 4$ for $d=10$; $2.5 \le 5$ for $d=11$).
   - If $d(f) \ge 12$: even $d/2 \le d - 6$ holds unconditionally, so $\mathrm{ch}_2(f) \ge 0$.
3. **6-Faces & Non-Needy 5-Faces:**
   - Neutral faces ($\mathrm{ch}_1 = 0$) send $0$ (except `(4,4,3,3,3)` acting strictly as a lossless relay from $F_{\text{opp}}$ to $F$); hence $\mathrm{ch}_2 = 0$.
   - Positive 5-faces and 6-faces send at most $\mathrm{ch}_1(f)$ total, so $\mathrm{ch}_2(f) \ge 0$ by construction; multi-needy crowding (`4a–4e`) is closed in `Gap 4` across all neutral `(4,4,3,3,3)` and `(4,4,3,3,3,3)` `(4,4)`-neighbors (and shared `deg(14)=4` in `4c-iii/iv`, `0` fails), while positive 5-face `(4,4)`-neighbors introducing Type-1–Type-2 adjacency (and the `4c` `deg(15)>=4`/`deg(16)>=4`/6-face boundary) remain in Section 4.
4. **Needy $(4,3^4)$-5-Faces ($F$, $\mathrm{ch}_1(F) = -1/2$):**
   - If any of $E_3, E_4, E_5$ is a $7^+$-face: Rule F1 gives $+1/2$ directly (`ch_2(F) = 0`).
   - Otherwise, $E_3, E_4, E_5 \in \{\text{5-face}, \text{6-face}\}$, falling into:
     - **Gap 1** (at least one of $E_3, E_4, E_5$ is also a needy $(4,3^4)$): Closed for `1d` neutral 5-face ring (`2400/2400`), `1a` Cairo + `F78` (`269/269`) and `1a-homo 8=11` (`13/13`), `1b` clean ring (`2606/2606`) + homomorphic `8=11` (`18/18`), `9=10` (`9/9`), and `1c` clean ring (`2375/2375`). Remaining dirty subcases form **Residual Subcase 1**.
     - **Gap 4** (positive $\ge +1/2$ face on $E_1/E_2$ or $F_{\text{opp}}$-relay through `(4,4,3,3,3)`): Closed for all neutral `(4,4,3,3,3)` and `(4,4,3,3,3,3)` `(4,4)`-neighbors (and shared `deg(14)=4` in `4c-iii/iv`); positive 5-face `(4,4)`-neighbors introducing Type-1–Type-2 adjacency (and the `4c` `deg(15)>=4` / `deg(16)>=4` / 6-face boundary) remain open in Section 4.
     - **Gap 2** (neutral/mixed surrounds around $F$): Closed across `H12`, `H16`, `H12-6face-side/end`, `H16-6face`, and all 12 non-T1–T2 mixed configs `G2-1a..h`, `G2-2a..b`, `G2-3a..b` (**0 fails**). Only the outer `(4,4,3,3,3)` / `(4,4,3^4)`-6-face T1–T2 boundary remains (**Residual Subcase 3**).
     - **Gap 3** (any low-surplus 5-face or 6-face with $0 < \mathrm{ch}_1 < 1/2$, i.e. total $5^+$-vertex bonus $< 1/2$ — including single-$5^+$-vertex faces `(5^+,3^4)`, `(5^+,4,3,3,3)`, `(5^+,3,4,3,3)` for $5 \le d \le 11$, two-$5^+$-vertex 5-faces `(5^+,5^+,3^3)`, and low-surplus 6-faces `(5^+,3^5)`, `(5^+,4^k,3^{5-k})`, `(5^+,5^+,3^4)`, etc. on $E_3, E_4, E_5$ — vs. 4 neutral neighbors): Closed whenever a `(4,3^5)`-6-face sits on the audited placements (`4013/4013`, `576/576`, `1538/1538`). All-5-face neutral surrounds and the mixed T1–T2 6-face case remain (**Residual Subcase 2**).

---

## 4. Exact Remaining Irreducible Residual Core (Honest Boundary)

Under unmodified-$G_1$ black-box cuts (`L3`, `L3B`, `L3C`, `Type2Absorption`, `Candidate A`), **exactly 3 small residual subcases** remain open. Every single remaining subcase forces adjacent Type-1 and Type-2 boundary vertices, placing it directly behind the **Black-Box No-Go Theorem** (Section 2.3):

1. **Residual Subcase 1 — Gap 1: Dirty Orientations of $(3,3)$-Adjacent Needy $(4,3^4)$-5-Faces (`1a`, `1b`, `1c`, `1d`) & Consecutive $7^+$-Face Boundary:**
   - **Verified exact counts** ([`p14d3_gap13_complete_audit.cpp`](p14d3_gap13_complete_audit.cpp), [`p14d3_gap13_ring_allchords.cpp`](p14d3_gap13_ring_allchords.cpp), [`p14d3_gap13_verify_clean.cpp`](p14d3_gap13_verify_clean.cpp)):
     - **`1b` ($H_{20}$, $d_0=4, d_5=4$):** Out of `16` valid 4-spoke neutral 5-face ring orientations, **`1` is clean (`2606/2606 L3`) and `15` are dirty** (all have T1–T2 adjacency or T2–T2 dist-2).
     - **`1c` ($H_{20}$, $d_0=4, d_6=4$):** Out of `9` valid 4-spoke neutral 5-face ring orientations, **`1` is clean (`2375/2375 L3`) and `8` are dirty** (all T1–T2/dist-2).
     - **`1d` ($H_{20}$, $d_4=4, d_6=4$):** Out of `1` valid 4-spoke neutral 5-face ring orientation, **`1` is clean (`2400/2400 L3`) and `0` are dirty**; open when $F_L$ or $F_R$ is a 6-face, positive face, or a $7^+$-face on the `(0,1,7)` corner (Consecutive $7^+$-Face Boundary).
     - **`1a`:** Closed for $F_L=(4,3,4,4,3)+F_{78}=(4,4,3,3,3)$ (`269/269`) and homomorphic `8=11` (`13/13`); open when $F_L$ carries a third $4^+$-vertex as `(4,3,4,4^+,3)` or `(4,3,4,5^+,3)` with T1–T2 adjacency, and in the Consecutive $7^+$-Face Boundary where `1a` (`(3,5)`), `1c`, or `1d` has $F_L$ as a $7^+$-face on the `(0,1,7)` corner.
     - *(Note: Closure of Gap 1 together with this Consecutive $7^+$-Face Boundary eliminates the possibility of two consecutive $(3,3)$-edges on a $7^+$-face bordering needy $(4,3^4)$-5-faces, since `R7` already rules out $\deg(x)=4$ at the third neighbor of their shared 3-vertex.)*

2. **Residual Subcase 2 — Gap 3: Low-Surplus Faces ($0 < \mathrm{ch}_1 < 1/2$) vs. 4-Neutral-Neighbor $(4,3^4)$:**
   - Covers all low-surplus 5-faces and 6-faces with $0 < \mathrm{ch}_1 < 1/2$ (total $5^+$-vertex bonus $< 1/2$): `(5^+,3^4)`, `(5^+,4,3,3,3)`, `(5^+,3,4,3,3)` ($5 \le d \le 11$), `(5^+,5^+,3^3)` (all pairs with $1/d$-class bonus $< 1/2$, e.g. $5 \le d, d' \le 7$ plus $\{5,8\},\{5,9\},\{6,8\},\{7,8\},\{7,9\}$), and low-surplus 6-faces (`(5^+,3^5)`, `(5^+,4^k,3^{5-k})`, `(5^+,5^+,3^4)`, etc.) on $E_3, E_4, E_5$.
   - **Verified exact counts** ([`p14d3_gap13_verify_clean.cpp`](p14d3_gap13_verify_clean.cpp), [`p14d3_gap13_enum.cpp`](p14d3_gap13_enum.cpp), [`p14d3_gap13_extra.cpp`](p14d3_gap13_extra.cpp)):
     - On all-5-face neutral surrounds:
       - **$H_{15}$ (`B` on `(2,3)`):** `16/16` neutral 5-face rings have T1–T2 adjacency (`no_T1T2=0, has_T1T2=16`).
       - **$H_{15}$ (`B` on `(1,2)`):** `21/21` neutral 5-face rings have T1–T2 adjacency (`no_T1T2=0, has_T1T2=21`).
       - **$H_{14}$:** `(2,3)` has `10/10` dirty, `(0,1)` has `11/11` dirty, `(1,2)` has `12/12` dirty.
     - On mixed 6-face surrounds with T1–T2 adjacency: e.g. `Gap 3 (B on (0,1), N1..N3=(4,3^5), N4=(4,4,3^4)-6-face)` yields `352` chord sets, `10696/10796 L3` with `100 FAIL` in SA-only `p14d3_gap13_extra.cpp` (L3B/L3C fallback not tested, Type-1–Type-2 outer 4-vertex present).

3. **Residual Subcase 3 — Gap 2 / Gap 4 Outer-Face T1–T2 Boundary (Outer `(4,4,3,3,3)` / `(4,4,3^4)`-6-Face & Positive `(4,4)`-Neighbor Branch):**
   - **Verified exact boundary** ([`p14d3_gap24_gap2.cpp`](p14d3_gap24_gap2.cpp), [`p14d3_gap24_gap4.cpp`](p14d3_gap24_gap4.cpp), [`routes_and_lit.md`](routes_and_lit.md)):
     - All 12 non-T1–T2 mixed surrounds `G2-1a..h`, `G2-2a..b`, `G2-3a..b` are `100%` closed (`0 FAIL`, up to `10867/10867 L3`).
     - Remaining boundary in **Gap 2**: when a neutral `(4,4,3,3,3)`-5-face or `(4,4,3^4)`-6-face sits on the surrounding ring so that its outer degree-4 vertex becomes a Type-2 boundary vertex adjacent in $H$ to a Type-1 boundary vertex (on $E_1/E_2$ or $E_3/E_5$), preventing an unmodified-$G_1$ black-box cut by the Black-Box No-Go Theorem.
     - Remaining unverified branch in **Gap 4**: when the `(4,4)`-neighbor of `4a, 4b, 4d-i, 4d-ii, 4e-sub1, 4e-relay01` is a **positive 5-face** (`(4,4,4,3,3)`, `(4,4,3,4,3)`, `(5^+,4,...)`) introducing Type-1–Type-2 adjacency (or `deg(15)>=4` on $F_6$ / `deg(16)>=4` / 6-face on $F_5$ in `4c`).

---

### Summary Verdict for Phase 3 Audit

| Component | Status | Verification Basis |
|---|---|---|
| General Cut Theorems (`L3`, `L3B`, `L3C`, `Type2Absorption`) | **100% Proved** | Lean 4 formalized in [`lean/problem14-cut-reductions/`](../lean/problem14-cut-reductions/) |
| Candidate A (`5-Band Edge-Split Type-2 Absorption`) | **100% Proved** | Full cycle proof (Section 2.2); verified `900/900`, `500/500`, `2900/2900`, `5900/5900` adv-$G_1$ |
| Black-Box No-Go Theorem (Parts (i) & (ii)) | **100% Proved** | Full $C_5$ + girth-$\ge 5$ proof (Section 2.3); confirmed across `g1mod_test` & `4e_sep` |
| Phase 1 & $7^+$-Face $+1/2$ Refinement | **100% Proved** | [`p14d3_ledger_audit.py`](p14d3_ledger_audit.py) + `gaps3` (`77/77`, `331/331`) + `(3^8)`–`(3^{11})` |
| `Gap 4 (4a–4e, neutral (4,4)-neighbors)`, `Gap 2` (12 families), `C1`, `R16b` Emb A | **100% Closed** | Exhaustive chord + single-vertex homomorphic audits (`FAIL=0`) |
| **Residual Core (Subcases 1, 2, 3)** | **Open (No-Go Barrier)** | Requires $G_1$-modifying reduction preserving planarity, girth $\ge 5$, and $\delta \ge 3$ (or 2-island cut) |
