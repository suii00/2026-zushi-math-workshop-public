# Problem 13 Deep Sprint Report (§8.2 Mode)

- **Target**: REGS Problem 2 (Beeler–Rodriguez / Fool's Solitaire) — *For every nontrivial connected graph $G$, does $\mathrm{Fs}(G) \ge \alpha(G)/2$ hold?*
- **Duration**: 2026-12-07 22:06 – 2026-12-08 00:30 JST (~2h 24m, 8 rotated subagent waves, 6 literature checkpoints, 6 independent §8.3 adversarial audits; zero scheduled tasks, zero diameter-$\le 6$ / banana-tree / edge-deletion detours).
- **Outcome**: **General REGS Problem 2 remains OPEN, with TWO complete, §8.3-audited theorems proved** (**All Trees** with strict $\mathrm{Fs}(T) > \alpha(T)/2$ and **All Connected Unicyclic Graphs**), plus an audited **Leaf-Block Reduction** to 2-connected blocks, **infinite 2-connected bipartite classes**, and **>300,000 exact counterexample checks (0 failures)** *(novelty claims pending human literature verification)*.

---

## 1. Audited Complete Theorems (All 100% §8.3 `PASS`)

### A. All Trees Theorem ([proof_edge_sum_trees.md](proof_edge_sum_trees.md), `PASS` by `p13-verifier-2`)
For **every nontrivial tree $T$** ($n \ge 2$, **no diameter bound**), proving five statements simultaneously by strong induction on $n$ with explicit 2–6 move splitting gadgets (**G1–G9**):
1. **Conjecture $(\star)$ (`P1`)**: $\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v) \ge \alpha(T)$ for every edge $uv \in E(T)$ (with equality iff $T$ is $P_4, S_{2,1},$ or $S_{2,2}$ on its central edge).
2. **Strengthened Neighbor Bound (`P2`)**: For every $r \in V(T)$, there exists $w \in N_T(r)$ with $\mathrm{Fs}(T, r) + \mathrm{Fs}(T, w) \ge \alpha(T) + 1$.
3. **Single-Hole (`P3`) & Two-Hole (`\diamond_2`, `\diamond_3`) Bounds**: $2\,\mathrm{Fs}(T, r) \ge \alpha(T) - 1$, $2\,\mathrm{Fs}(T, \{u, v\}) \ge \alpha(T) - 1$, and $\mathrm{Fs}(T, v) + \mathrm{Fs}(T, \{u, v\}) \ge \alpha(T)$.
4. **Main Tree Corollary**: $\mathrm{Fs}(T) \ge \left\lceil \frac{\alpha(T) + 1}{2} \right\rceil > \frac{\alpha(T)}{2}$ for all nontrivial trees $T$.
5. **Corollary `(L1)` for All Trees**: If $\alpha(T) = \alpha(T - r) + 1$, then $\mathrm{Fs}(T, r) \ge \lceil \alpha(T)/2 \rceil$.

### B. All Connected Unicyclic Graphs & Arbitrary Two-Hole Tree Lemma ([proof_unicyclic_cactus.md](proof_unicyclic_cactus.md), `PASS` by `p13-verifier-6`)
1. **Theorem 1 (All Connected Unicyclic Graphs)**: Every connected unicyclic graph $G$ satisfies $\mathrm{Fs}(G) \ge \lceil \alpha(G)/2 \rceil \ge \alpha(G)/2$ (proved by anchoring at a cycle vertex $v_0$ of degree $\ge 3$, cleanly bypassing Bridge A/B parity obstructions).
2. **Theorem 2 (Arbitrary Two-Hole Tree Lemma)**: For every tree $T$ ($n \ge 2$) and **every pair of distinct vertices $x, y \in V(T)$**, $2\,\mathrm{Fs}(T, \{x, y\}) \ge \alpha(T) - 1$.
3. **Theorem 3 & Theorem 4**: Established `(H1)`, `(H2)` (vacuously), and `(H3)` for **all cycles $C_m$** ($m \ge 3$) and for **all 2-connected bipartite outerplanar graphs** (and Hamiltonian bipartite graphs, with $(P_2)$ for $k \ge 3$). Also proved the **5-Move $(C_4, C_4)$ Macro** resolving the Bridge A obstruction on cactus stars.

### C. Block-Cut / Leaf-Block Reduction ([proof_block_cut_reduction.md](proof_block_cut_reduction.md), `PASS` by `p13-verifier-6`)
1. **Theorem 1 (Leaf-Block Reduction)**: Reduces $\mathrm{Fs}(G) \ge \lceil \alpha(G)/2 \rceil$ for ALL nontrivial connected graphs $G$ to **(H1)** (`RF-from-any-h-in-I` + explicit $K_m$ sequence) and **(H2)** (`L2-via-MIS`: when $\alpha(B) = \alpha(B-r)+1$, $\exists S \subseteq I \setminus \{r\}$ reachable from hole $r$ of size $\ge \lceil \alpha(B-r)/2 \rceil$) on 2-connected blocks, plus `(L1)`, $(\star)$, $(P_3)$ on smaller connected graphs.
2. **Theorem 2 (`(H4)` Elimination)**: Bypassed the $K_3$ failure of $\mathrm{Fs}_{\text{no-}r}(B, r) \ge \lceil \alpha(B')/2 \rceil$ by starting from a hole $h \in I$ avoiding $r$.
3. **Theorem 3 (Exact Residual Bridges)**: Pinpointed the two exact obstructions to lifting `(L1)`, $(\star)$, $(P_3)$ black-box from 2-connected blocks to general connected graphs: **Bridge A** ($C_4$ failing $(P_2)$) and **Bridge B** (internal 2-connected block $B_0$ with multiple Type-$+1$ attachments).

### D. 2-Connected Bipartite & $\delta \ge 3$ Mechanisms ([proof_2conn_bip_and_delta3.md](proof_2conn_bip_and_delta3.md), `PASS` by `p13-verifier-5`)
1. **Bipartite Move Conservation & Single-Hole Walk (SHW) Theorem**: Proves `RF-from-any-h-in-I` ($|S| = \alpha - 1$) for **all $H$-Hamiltonian bipartite graphs** and **all 1-subdivisions $S(G_0)$ of Hamiltonian graphs** (plus degree-2 path contraction).
2. **Three Infinite Non-SHW Families** via explicit multi-move Reverse-HI macros:
   - **$S(K_{2,m})$ ($m \ge 2$)**: $\mathrm{RF} \ge 2m - \lfloor m/2 \rfloor \ge \frac{3}{4}|I|$,
   - **$\Theta(L=3, k)$ ($k \ge 2$)**: $\mathrm{RF} \ge k + 1 - \lceil k/3 \rceil \ge \lceil |I|/2 \rceil$,
   - **$\text{Hub-Star}(k)$ ($k \ge 2$)**: $\mathrm{RF} \ge \lceil (k+1)/2 \rceil$.
3. **Sharp Separation (`4-pocket K33-e`)**: A 26-vertex 2-connected bipartite graph ($\delta = 3, \Delta = 4$) fails SHW at $x_{\text{hub}}$, forcing $\mathrm{RF}(G, I, x_{\text{hub}}) \le |I| - 2 = 11$ (refuting $|S| \ge |I| - 1$ for general $\delta \ge 3$ 2-connected bipartite graphs).
4. **2-Vertex-Cut Criterion (`p13-proof-architect-5`)**: Proved exact 3-move splitting $\{a, b, u_A, u_B\}$ from hole $a$ holds **iff** $\mathrm{dist}_G(a, b) \le 4$ ($|A|, |B| \ge 2$); refuted naive $\mathrm{Fs}(A)+\mathrm{Fs}(B)$ splitting via $K_{2,4} \cup_{\{a,b\}} K_{2,4}$.

---

## 2. Literature & Novelty Check (`p13-lit-scout-1..6`, through Dec 2026)
- **REGS Problem 2** remains **OPEN** across arXiv, aiXiv (homepage/search-indexed), Hexagon, Zenodo, ETSU theses, and journals through Dec 2026.
- **AI Literature Check (Human Verification Pending; Novelty Not Claimed Yet)**: AI literature scouts (`p13-lit-scout-1..6`) found no prior published proof in scanned sources for $\mathrm{Fs}(T) > \alpha(T)/2$ (all trees without diameter restrictions), $\mathrm{Fs}(G) \ge \alpha(G)/2$ (all unicyclic graphs), the edge-sum invariant $\mathrm{Fs}(G,u)+\mathrm{Fs}(G,v) \ge \alpha(G)$, 2-move hole-splitting, or `RF-from-any-h-in-I` ($S(G_0)$, $H$-Hamiltonian, $S(K_{2,m})$, $\Theta(3^k)$). Because these are natural statements and AI search is not exhaustive, **novelty is NOT claimed until verified directly by human literature review**.
- **No connected graph $G \neq C_4$ with $\mathrm{Fs}(G)/\alpha(G) < 2/3$** is known in the literature (the $5/6$ remark in Beeler–Walvoort 2015 needs [correction](../lean/edge-loss/DiameterFour.md). The ratio is $2/3$ on $P_5, C_6, K_{2,3}, B(3,1)$).

---

## 3. Refuted Conjectures & Counterexample Hunt Summary (0 REGS Counterexamples)

### Refuted Intermediate Conjectures (Saved Proof Time!)
- **Arbitrary-Max-IS Tree RF**: $\mathrm{RF}(T, I)/|I| = 1/(k+1) \to 0$ on spider $T_k$, and **$0/7 = 0$ at $n=14$**.
- **Global Chord Monotonicity** ($G, G-e$ 2-connected, $\alpha(G)=\alpha(G-e)$): holds for $n \le 7$, **refuted at $n=8, m=12$** (720 bipartite witnesses, $\mathrm{Fs}: 4 \to 3$).
- **2-Connected `Maximal-IS RF`**: holds for $n \le 7$, **refuted at $C_8$** ($1/3$ on $I=\{0,3,5\}$).
- **Exact 3-move 2-cut splitting** (`{a,b,1 in A, 1 in B}`): **refuted at $C_{10}$** and $n=11$ non-cycle ($\mathrm{dist}(a,b) \ge 5$).
- **Literal `(H4)`**: fails on $K_3$ (unique failure across $1{,}026{,}505$ 2-connected $n \le 7$ graphs).

### Exhaustive & Evolutionary Verification Coverage (All `0` REGS Failures)
- **All connected graphs $n \le 8$**: $12{,}112$ unlabeled ($n \le 8$) + $1{,}893{,}731$ labeled ($n \le 7$) — **0 failures** for REGS, $(\star)$, $(P_3)$, `(L1)`.
- **All trees $n \le 18$**: $217{,}755$ unlabeled trees (`13,187` for $n \le 15$ + `204,568` for $n = 12..18$, $3.34\text{M}$ edges) — **0 failures**; for $n \ge 12$, every edge satisfies $\mathrm{Fs}(T, u) + \mathrm{Fs}(T, v) \ge \alpha(T) + 2$ ($\ge \alpha(T) + 3$ for $n \ge 17$).
- **All 2-connected graphs $n \le 9$ + $n = 10..20$**: $201{,}727$ unlabeled ($n \le 9$) + $1{,}026{,}505$ labeled ($n \le 7$) + $1{,}730{,}394$ ($n = 8..18$) — **0 failures** for `RF-from-any-h-in-I` (9.6M+ triples), **(H2)** ($1.52\text{M}$ pairs $n \le 7$ + $23.4\text{k}$ $n=8..18$), $(\star)$, $(\dagger)$.
- **3-connected & $\delta \ge 3$ 2-connected**: $238{,}740$ 2-connected $\delta \ge 3$ ($n \le 7$) + $43{,}529$ 3-connected ($n = 8..16$, $503{,}544$ MISs) — **0 failures** for `Maximal-IS RF`.
- **Deep REGS Ratio Hunt ($n \le 30$)**: **0 graphs** $< 2/3$ for $n \ge 5$ across $>300{,}000$ connected graphs ($C_4$ is uniquely $1/2$; exact $2/3$ witnesses found up to $n = 22$, e.g. `C4_banana_P2_3` $6/9$ and `C4_banana_P4_3` $8/12$).

---

## 4. Exact Remaining Open Core for Full REGS Problem 2
1. **Prove `(H1)` (`RF-from-any-h-in-I`) and `(H2)` (`L2-via-MIS`) for all 2-connected graphs** — specifically closing (a) general 2-connected bipartite graphs (via Hall matching + Reverse-HI recycling), (b) 2-connected $\delta \ge 3$ / 3-connected `Maximal-IS RF`, and (c) relaxed 2-cut handoff/composition (`S`-ears & `R`-leaves in SPQR decomposition).
2. **Lift `(L1)`, $(\star)$, and $(P_3)$ across Bridges A & B** (specifically extending the 5-Move $(C_4, C_4)$ Macro and handling internal 2-connected blocks $B_0$ with multiple external attachments).
3. **Full log & audited proofs**: See [routes_and_lit.md](routes_and_lit.md), [proof_edge_sum_trees.md](proof_edge_sum_trees.md), [proof_unicyclic_cactus.md](proof_unicyclic_cactus.md), [proof_block_cut_reduction.md](proof_block_cut_reduction.md), and [proof_2conn_bip_and_delta3.md](proof_2conn_bip_and_delta3.md).
