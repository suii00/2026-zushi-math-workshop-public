# Wave 5 Report: 2-Connected Bipartite Mechanisms & $\delta(G) \ge 3$ `Maximal-IS RF`

## 1. Bipartite Conservation Law & Single-Hole Walk Theorem

Let $G = (I \sqcup H, E)$ be a bipartite graph with $|I| \ge 2$ and target hole $h \in I$.
Every reverse Fool's Solitaire move $z \to (y, x)$ (replacing a peg at $z$ by pegs at empty neighbors $y, x$ along a 2-path $z-y-x$) has $z, x$ on the same side and $y$ on the opposite side:
- **Reverse IH** ($x \to (y, x')$ with $x, x' \in I, y \in H$): $\Delta |I_{\text{full}}| = 0$, $\Delta |H_{\text{full}}| = +1$.
- **Reverse HI** ($y \to (x, y')$ with $y, y' \in H, x \in I$): $\Delta |I_{\text{full}}| = +1$, $\Delta |H_{\text{full}}| = 0$.

**Lemma 1 (Conservation Law).** Any reverse-fill sequence from $S \subseteq I$ to $V(G) \setminus \{h\}$ ($h \in I$) uses exactly $|H|$ Reverse IH moves and exactly
$$k_{\mathrm{HI}} = |I| - 1 - |S|$$
Reverse HI moves. Consequently, $|S| \ge \lceil |I|/2 \rceil \iff k_{\mathrm{HI}} \le \lfloor |I|/2 \rfloor - 1$.

**Theorem 1 (Single-Hole Walk Criterion).** Let $G = (I \sqcup H, E)$ be bipartite with $|I| \ge 2$ and $r = |H| \ge 1$. Suppose that for $h \in I$ there exists a walk
$$w_0 - y_1 - w_1 - y_2 - \dots - y_r - w_r = h$$
such that $(y_1, \dots, y_r)$ is a permutation of $H$, $w_0, \dots, w_r \in I$, and $w_{i-1} \neq w_i$ for every $1 \le i \le r$ (vertices in $I$ may repeat when $|i-j| \ge 2$). Then $S = I \setminus \{w_0\}$ (of size $|I| - 1 \ge \lceil |I|/2 \rceil$) reverse-fills $V(G) \setminus \{h\}$ via the $r$ Reverse IH moves $w_i \to (y_i, w_{i-1})$ ($i = 1, \dots, r$).

*Proof.* By induction on $i = 0, 1, \dots, r$, after $i$ moves the occupied set is $(I \setminus \{w_i\}) \cup \{y_1, \dots, y_i\}$. At step $i$, $w_i \neq w_{i-1}$ ensures $w_i$ is occupied, $y_i \notin \{y_1, \dots, y_{i-1}\}$ ensures $y_i$ is empty, and $w_{i-1}$ is empty; edges $w_i y_i, y_i w_{i-1} \in E$ make $w_i \to (y_i, w_{i-1})$ valid. At $i=r$, the state is $(I \setminus \{h\}) \cup H = V(G) \setminus \{h\}$. $\square$

### Proved General Classes from Theorem 1

- **Corollary 1A ($H$-Hamiltonian Bipartite Graphs — generalizing balanced Hamiltonian bipartite graphs).** Every connected bipartite graph $G = (I \sqcup H, E)$ ($|I| \ge |H| \ge 2$) having a cycle $C$ covering $H$ ($H \subseteq V(C)$, with arbitrary unmatched vertices $I \setminus V(C)$) satisfies `RF-from-any-h-in-I` with $|S| = |I| - 1$.
  - *Proof.* Write $C = (x_1 - y_1 - \dots - x_r - y_r - x_1)$. If $h \in V(C)$, rotate $C$ so $x_1 = h$ (giving a Single-Hole Walk $h = x_1 - y_1 - \dots - y_r - x_1$). If $h \notin V(C)$, pick any neighbor $y^* \in H \subseteq V(C)$ of $h$ (exists by connectivity), rotate $C$ so $y_r = y^*$, and append $w_r = h$; since $h \notin V(C)$, $h \neq x_r$. $\square$
- **Corollary 1B (1-Subdivisions of Hamiltonian Graphs).** For every Hamiltonian graph $G_0$ with $|V(G_0)| \ge 3$, its 1-subdivision $S(G_0)$ ($H = V(G_0)$, $I = E(G_0)$) satisfies $\alpha(S(G_0)) = |E(G_0)|$ and `RF-from-any-h-in-I` with $|S| = |E(G_0)| - 1$.
  - *Proof.* Since $\delta(G_0) \ge 2$, every $U \subseteq V(G_0)$ has $|E_{G_0}(U, V_0)| \ge \frac{1}{2}\sum_{u\in U}\deg(u) \ge |U|$, so every IS $J$ of $S(G_0)$ satisfies $|J| = |U| + |J \cap E_0| \le |U| + (|E_0| - |E_{G_0}(U, V_0)|) \le |E_0|$. For any $h = e \in E_0$ and Hamiltonian cycle $C = (v_1, \dots, v_r, v_1)$ ($r \ge 3$): if $e = v_r v_1 \in E(C)$, use $e - v_1 - e_{12} - v_2 - \dots - e_{r-1,r} - v_r - e$; if $e = u v \notin E(C)$, rotate $C$ so $v_r = u$ and use $e_{r,1} - v_1 - e_{12} - \dots - e_{r-1,r} - v_r - e$. Since $r \ge 3$, consecutive edges in $I$ are distinct. $\square$
- **Corollary 1C (2-Edge Ear Expansion Preserving SHW).** Under the simple-graph condition $u_0 \neq u_4$ (so the contracted graph stays simple and $w_{i-1} \neq w_i$ holds), contracting a degree-2 path $u_0 - u_1 - u_2 - u_3 - u_4$ ($u_1, u_3 \in H, u_2 \in I$) to $u_0 - u^* - u_4$ ($u^* \in H$) preserves Single-Hole Walks ending at any $h \in I \setminus \{u_2\}$.

---

## 2. Sharp Limitations of Single-Hole Walk & Exact Reverse-HI Families

### 2.1 Sharp Separation at 2-Connected Bipartite with $\delta(G) = 3, \Delta(G) = 4$ ($n = 26$)
Consider **`4-pocket K33-e`** ($n = 26$, 2-connected bipartite with $\delta(G) = 3, \Delta(G) = 4$, $|I| = |H| = 13$ — 24 pocket vertices of degree 3 and 2 hub vertices $y_{\text{hub}}, x_{\text{hub}}$ of degree 4): four copies of $K_{3,3} - e$ whose two degree-2 vertices ($h_p \in H, i_p \in I$) attach to a 2-cut $\{y_{\text{hub}}, x_{\text{hub}}\}$ ($h_p - x_{\text{hub}}$, $i_p - y_{\text{hub}}$).
- Exact bitmask DP (`test_4pocket_k33.cpp`) over all $2^{13} \times 13$ states proves `shw_fails = 1/13` (specifically at $h = x_{\text{hub}}$, since entering/exiting more than two pockets exhausts $y_{\text{hub}}$).
- By Lemma 1, `RF(G, I, x_hub) <= |I| - 2 = 11` (refuting $|S| \ge |I| - 1$ for 2-connected bipartite graphs with $\delta(G) \ge 3$, and hence for 2-connected $\delta \ge 3$ graphs; note that `3-pocket K33-e`, which IS cubic 3-regular, has `shw_fails = 0/10`, so whether $|S| \ge |I| - 1$ holds for all cubic 2-connected bipartite graphs remains open).
- Randomized priority greedy (`test_greedy_alg.cpp`) reaches $|S| = 11/13 \ge 7$.

### 2.2 Three Proved Infinite Non-SHW Families via Reverse-HI Macros

Using two reusable Reverse-HI macros (`verify_constructions.py`, `verify_all_families.py`, `verify_hub_star_and_even_theta.py`):
- **3-Move Pair-Peeling Macro** (at an empty pole $v_0 \in H$):
  $$x_2 \to (y_2, x_2'), \quad x_1 \to (v_0, x_2), \quad v_0 \to (x_1, y_1)$$
  fills $\{x_1, y_1, x_2, y_2, x_2'\}$ and leaves $v_0$ empty again.
- **4-Move Triple-Path Macro** (on $\Theta(L=3, k)$ with $0=1, 1=0$, empty $x_a$, full $x_b, x_c$):
  $$x_c \to (y_c, 1), \quad 0 \to (x_a, y_a), \quad x_b \to (0, x_c), \quad 1 \to (y_b, x_b)$$
  fills all three paths $a, b, c$ while preserving $(0=1, 1=0)$.

**Theorem 2 (Infinite Non-SHW Bipartite Families).** For all parameters below, `RF-from-any-h-in-I` holds constructively (all moves verified step-by-step):
1. **$S(K_{2,m})$ ($m \ge 2$, $|I|=2m, |H|=m+2$)**: $\mathrm{RF}(S(K_{2,m}), I, h) \ge 2m - \lfloor m/2 \rfloor \ge \frac{3}{4}|I|$ (verified $m = 2..15$).
2. **$\Theta(L=3, k)$ ($k \ge 2$, $|I|=|H|=k+1$)**: $\mathrm{RF}(\Theta(3^k), I, h) \ge k + 1 - \lceil k/3 \rceil \ge \lceil |I|/2 \rceil$ for all $h \in I$ (for $k = 3q + 1$, this equals $(2|I| - 1)/3 < \frac{2}{3}|I|$, while still satisfying $\ge \lceil |I|/2 \rceil$ with equality at $k = 4$ and strictly exceeding $\lceil |I|/2 \rceil$ for all $q \ge 2$; verified $k = 2..18$; exact optimal match $k=4..9$, asymptotically approaching $2/3$).
3. **$\text{Hub-Star}(k)$ ($k \ge 2$, $|I|=|H|=k+1$)**: $\mathrm{RF}(\text{Hub-Star}(k), I, h) \ge \lceil (k+1)/2 \rceil$ for all $h \in I$ (verified $k = 2..20$; exact optimal values: $3/4, 3/5, 4/6, 5/7, 6/8, 6/9$ for $k=3..8$).

---

## 3. Empirical Findings & Structural Mechanisms for $\delta(G) \ge 3$ and Bipartite

1. **Bipartite Single-Hole Walk Coverage (`test_bip_algorithms.cpp`, `test_bip_shw_deg3.cpp`)**:
   - Random 2-connected bipartite graphs ($n = 6..14$, $|I| = \alpha(G)$): **17,786 / 17,797** admit a Single-Hole Walk for all $h \in I$ (only 11 failures at $n = 13, 14$, all caused by $\ge 3$ degree-2 vertices/dead-ends in $H$).
   - Random 2-connected bipartite graphs with $\deg(y) \ge 3$ ($\forall y \in H$): **4,716 / 4,716** (`shw_fails = 0`); `2-pocket K33-e` ($n=14$): `0/7`; `3-pocket K33-e` ($n=20$): `0/10`. First failure occurs at `4-pocket K33-e` ($n=26$).
   - Randomized priority greedy (`test_greedy_alg.cpp`): **0 / 2,967** failures on random 2-connected bipartite graphs $n = 6..16$.
2. **2-Connected $\delta(G) \ge 3$ `Maximal-IS RF-from-any-h-in-I` (`test_delta3_m1.cpp`, `explore_both_mechanisms.cpp`, `test_delta3_shw_ge3.cpp`)**:
   - Exhaustive $n = 5..7$ (all **238,740** 2-connected $\delta \ge 3$ graphs, **1,375,283** maximal ISs with $|I| \ge 2$, all $h \in I$): **0 failures** for `|S| >= |I| - 1` (`below_|I|-1 = 0`, `fail_ceil = 0`).
   - Moreover, restricting to **zero Reverse HI moves** (`no_HI`, `test_delta3_shw_ge3.cpp`) on $n \le 7$ with $|I| \ge 3$: **0 / 178,240** failures! (All 3,780 `no_HI` failures at $n \le 7$ had $|I| = 2$, where $x_1 \to (y, y')$ consumes $x_1$ and requires one Reverse HI move to re-enter $I$.)
   - Random $n = 8..13$ (including constructed 2-cuts): **0 / 22,400** MISs below $|I| - 1$; cubic 2-conn bipartite $n = 8..14$: **0 / 300** below $|I| - 1$; cubic diamond rings ($n=12, 16$) and 2-pocket $K_{3,3}-e$ ($n=14$): **0** below $|I| - 1$.
   - Why $\delta(G) \ge 3$ separates `Maximal-IS RF` from $C_8$ (where $I=\{0,3,6\}$ fails at $1/3$): in any graph with maximal IS $I$ and $H = V \setminus I$, every $y \in H_1 = \{y \in H : |N(y)\cap I|=1\}$ satisfies $|N(y)\cap H| \ge \delta(G) - 1 \ge 2$, providing immediate Forward HH-into-I (`+1` in $I$, `-2` in $H$) and $H$-internal annihilation moves (`y_3 ->over x_3 -> y_1` + `y_4 ->over y_1 -> x_3`), preventing trapped degree-2 edges in $H$.
