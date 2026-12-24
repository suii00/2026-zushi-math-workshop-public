# Problem 14 Deep Sprint Report (§8.2 Mode)

- **Target**: Araújo–Cohen–Giroire–Havet (2012) Problem 34 — *Does every planar graph of girth $\ge 5$ admit a good edge-labeling?*
- **Duration**: 2026-12-07 19:18 – 21:25 JST (~2h 07m, 7 rotated subagent waves, 4 timed literature checkpoints, 2 independent §8.3 adversarial audits; zero scheduled tasks, zero special-case/side-problem detours).
- **Outcome**: **Open (Strong Evidence for TRUE; $\delta(G) \ge 3$ Remains Open Modulo 3 Residual Sub-Gaps; General Cut Theorems & Obstructions Proved)**. Terminated cleanly on time-box without violating §8.2(3) or 3a–3d. (Discharging yields no theorem until every residual case closes.)

---

## 1. Key New Mathematical Results (Verified & Audited)

### A. Four New General Reduction Theorems for Good Edge-Labelings
All four strictly generalize matching-cut reduction and were independently audited (`verifier-1`, `verifier-2`):

1. **Lemma 3 — Star-Separated Cut (`PASS`, `verifier-1`)**:
   If $V(G)=V_1\sqcup V_2$ is a **1-island** ($\deg_{V_1}(v)\le 1\ \forall v\in V_2$) and $G_2=G[V_2]$ admits a good edge-labeling $\phi_2$ such that for every $a\in V_1$, no $p\in V_2$ reaches two distinct neighbors $w,w'\in N_G(a)\cap V_2$ in $(G_2,\phi_2)$ (including 0-edge paths), then $G$ is reducible ($\phi_1,\phi_2\subset(0,1)$, $F=E(V_1,V_2)\subset(1,2)$).
2. **Theorem A — Edge-Split Lemma 3B (`PASS`, `verifier-2`)**:
   For a 1-island $G_2=G[V_2]$ with boundary $W$, partition $W = W^- \sqcup W^+$ at the **edge** level (external blocks $B_a = N_G(a)\cap V_2$ *may* be split across $W^-$ and $W^+$). If $(G_2,\phi_2)$ is good and satisfies:
   - (C1) no $w^-\in W^-$ reaches any $w^+\in W^+$ in $(G_2,\phi_2)$,
   - (C2') for every $a\in V_1$ and $v\in V_2$, at most one $w^-\in B_a\cap W^-$ reaches $v$,
   - (C3') for every $a\in V_1$ and $u\in V_2$, $u$ reaches at most one $w^+\in B_a\cap W^+$,
   then $F^-\subset(-2,-1), \phi_1,\phi_2\subset(0,1), F^+\subset(2,3)$ yields a good edge-labeling of $G$.
3. **Theorem B — Lemma 3C: Post-$F^+$ Escape Cut (`PASS`, `verifier-2`)**:
   For a 1-island $G_2=G[V_2]$, partition $E(G_2)=E_2^0\sqcup E_2^{++}$ with $\phi_2(E_2^0)\subset(0,1), \phi_F(F)\subset(2,3), \phi_2(E_2^{++})\subset(3,4)$. If (E1) every $v\in V_2$ is reachable in $E_2^{++}$ from $\le 1$ vertex of $W$, (E2) every $u\in V_2$ reaches $\le 1$ vertex of $B_a$ in $E_2^0$, and (E3) no $u\xrightarrow{E_2^0} w_1\xrightarrow{F} a\xrightarrow{F} w_2\xrightarrow{E_2^{++}} v$ collides with $u\xrightarrow{G_2} v$, then $G$ is reducible.
4. **Type-2 Absorption — Unified BFT11 + Lemma 3 (`PASS WITH CAVEAT`, `verifier-2`)**:
   Extends Bode–Farzad–Theis (2011, `arXiv:1109.1125`) `lem:fundamental` by dropping `swell (c)` (allowing shared external neighbors among type-1 vertices if every path between them in $H$ has an interior local minimum), **provided $H$ is induced on $V_1(H)\times V_2(H)$** (verified across 46/46 partitions = 13,800/13,800 adversarial tests; negative test confirmed the induced hypothesis is necessary).
5. **Leaf-Boundary Island Lemma (3-line proof)**:
   Any proper subgraph $H\subset G$ whose boundary consists entirely of 2-vertices of $G$ that are leaves of $H$ is unconditionally reducible by Lemma 3.

### B. Exact Global Non-Discharging Obstructions (Ruled Out Cleanly)
- **Theorem 1**: Double-star arboricity $\mathrm{dsa}(G)\le 2$ + girth $\ge 5 \implies$ good (strictly generalizes $\mathrm{sa}(G)\le 2$).
- **Theorems 2 & 3 (Complete Local-Length $k$-Layer Classification & Density Wall)**: Every local-length $k$-layer forest labeling sufficient for girth $\ge 5$ is one of $\mathrm{dsa}(G)\le 2$, $M\sqcup C$, or $\chi'(G)\le 3$, and **forces $|E(G)|\le \frac{3}{2}|V(G)|$ whenever $\delta(G)\ge 3$** — provably failing on the Pentagonal Icositetrahedron ($n=38, m=60 > 57$).
- **Meta-Obstruction**: By Mehrabian (2012) high-girth bad bipartite graphs, pure $\chi\le 3$, Borodin–Glebov $(I,F)$, multitrees, and dual nowhere-zero 3-flows cannot imply goodness. Face-by-face lifting fails at shared path length 2.
- **Black-Box Dvořák–Norin Wall**: Dvořák–Norin (2017, `arXiv:1710.02727` Cor. 12) guarantees bounded-size 1-islands in all planar girth-$\ge 5$ graphs, but $P_5$ ($W=V$, $\delta\ge 2$) and the 9-vertex $C_5\cup C_6$ ($W=V$, $\delta\ge 3$) are UNSAT for all 5-band universal extensions (L3/L3B/L3C).

---

## 2. Discharging Progress on Minimal Counterexamples

### A. $\delta(G) \ge 3$ (Open in Euler Form 2: $\sum(2d-6)+\sum(d(f)-6)=-12$; 3 Residual Sub-Gaps Remain)
In any minimal planar girth-$\ge 5$ counterexample with $\delta(G)\ge 3$:
- **Unconditional light-5-face bounds ($t_1(v)$ = incident $(d,3^4)$-5-faces)**:
  - **4-vertex**: $t_1(v) \le 1$ (**R7** 6/6 L3 + **`Bottleneck 2b`** 50/50 Edge-Split L3B — eliminates Case 4A completely!).
  - **5-vertex**: $t_1(v) \le 2$ (**`B1-strong`** 22/22 Type-2 Absorption across all 4 chord sets).
  - **6-vertex**: $t_1(v) \le 4$ (**`B1-6v`** 700/700 L3 across all 29 chord sets).
  - **Consequence**: **Every face incident to any $5^+$-vertex has strictly positive charge ($\mathrm{ch}_1 > 0$)!** Only $(4,3^4)$-5-faces whose 4-vertex lies on four 5-faces remain needy ($\mathrm{ch}_1 = -1/2$).
- **Major Zero-Charge Seas & Crowded Configurations Killed**:
  - **Cairo sea**: **(R9) $H_{12}$** (106/106 L3, audited) & **(R10) $H_{16}$** (598/598 L3, audited).
  - **Pentagon–Hexagon Sea 2**: **(R16a)** `(4,3^4)` adj `(4,3^5)`-6-face (31/31 L3C & 2/2 Type-2, audited); **(R17)** two adj `(4,3^5)`-6-faces (2/2 Type-2, audited); **(R16b)** opposite `(4,3^5)`-6-face (Embedding B 3/3 + Embedding A base 14/14; *caveat*: Embedding A planar chords remain to be verified).
  - **Other verified kills**: **(R3-6)/(R3-7)** $(3^6)/(3^7)$-faces; **(T4)** adj $(4,4,3^3)$-faces; **(R11)–(R13)** paired $(4,3^4)$-faces; **(R14)–(R15)** 6-face $H_{12}/H_{16}$; **(R18)/(R18-6)** Placement 2a; **(R19)** Placement 2c-i in Cairo surround; **(R20a–d)** crowded 6-faces; **Config A** (118/118 L3/L3C) & **C3** (161/161 L3/L3C).

### B. $\delta(G) \ge 2$
- **BFT11 (`arXiv:1109.1125`) §§2–5 transfer verbatim** to girth $\ge 5$ without $\mathrm{avg\,deg}<3$ (sail-discharging pays all 2-vertices).
- **20+ verified $\delta=2$ reductions**: `A1`, `D1b`–`D3g`, `D4e`, plus **`D4a`** (20/20 L3B, audited) and **`D4c`** (10/10 L3C & 3/3 Type-2, audited).
- **Euler Form 1** ($\sum(3d-10)+\sum(2d(f)-10)=-20$) resolves the Form 2 $2d$-slope collision for high-degree vertices ($d\ge 10$ for $(4^+,2,4^+)$; $d\ge 20$ for $(4^+,2,3)$).

### C. Single Unified Remaining Bottleneck (for Both $\delta \ge 3$ and $\delta \ge 2$)
All 3 residual $\delta \ge 3$ sub-gaps (**Placements 2b & 2c-ii** of $(3,3)$-adjacent $(4,3^4)$-faces; **low-surplus $(5,4,3,3,3)$** vs. 4-neutral-neighbor $(4,3^4)$; **`C1`** 2/143 failing partitions) and the $\delta=2$ bounded-degree fan share **the exact same theoretical barrier**:
> **A vertex with $\deg_{V_1} = 2$ (Type-2) adjacent to a vertex with $\deg_{V_1} = 1$ (Type-1)** — which violates both 1-island cuts (L3/L3B/L3C) and BFT11 `decent` (`dist(type-1, type-2) >= 2`).

---

## 3. Counterexample Track Summary (>100,000 Graphs, 0 Counterexamples)

- **Compact Explicit MC-Free Witness (`SphereRing(2,0)`, audited `PASS`)**:
  - $n=26, m=40 = \frac{5}{3}(n-2)$ (all 5-faces, $\delta=2, \Delta=6$), **planar**, **girth 5**, **brute-force verified `has_MC = NO`** (all $2^{25}-1$ partitions), **exact verified `sa(G) > 2`** (77 nodes, killing $\mathrm{sa}(G)\le 2$ universally), $\mathrm{mad} > 3$, zero (R1)–(R7). Yet **GOOD in 0.016 ms**, and the entire infinite family `SphereRing(m, sym)` admits an explicit $(4m-1)$-vertex tree Lemma 3 cut.
- **Exhaustive Stress Tests (100% GOOD in $\le 4.5\text{ ms}$)**:
  - 2,750+ natural/extremal planar girth-5 graphs + 19,000+ evolutionary mutations: 0 MC-free, 0 BAD.
  - 214 glued/mutated MC-free $\delta=2$ planar girth-5 graphs (up to $n=245, m=405, \bar{d}=3.306$): 0 BAD.
  - 10 spherical Cairo-defect pentagulations (`CairoBox(1x1x1..3x3x3)`, up to $n=326, m=540$, `sa(G) > 2`): all `has_MC=YES`, 0 BAD.
  - 70,000+ $\delta\ge 3$ planar girth-5 graphs (up to 8/122 forced monochromatic edges): **0 MC-free** (whether every $\delta\ge 3$ planar girth-5 graph has a matching cut remains an open question!), 0 BAD.
  - 60+ targeted barrier graphs (Sea 2, crowded $(4,4,4,3,3)$, `D4a`/`D4c` stitched into `SphereRing`): 0 BAD ($\le 1.03\text{ ms}$).

---

## 4. Recommended Next Research Step (Beyond This Sprint)
1. **Break the Type-1–Type-2 adjacency barrier**: Formulate a cut/extension lemma where a single Type-2 vertex $v$ may be adjacent to Type-1 vertices (e.g., via a 2-band / escape hybrid combining BFT11 decent labelings with Lemma 3C's $E_2^{++}$ escape band!). That single lemma would immediately close the final ~5% of $\delta(G) \ge 3$ (a publishable Grade A theorem: *every planar graph of girth $\ge 5$ and $\delta(G) \ge 3$ admits a good edge-labeling*).
2. **Independent sub-problem**: Verify whether every planar graph of girth $\ge 5$ and $\delta(G) \ge 3$ has a **matching cut** (open in the literature; Bonsma 2009 uses $\delta=2$, and 70,000+ tested $\delta\ge 3$ graphs all had matching cuts).
3. **Full log**: See [routes_and_lit.md](routes_and_lit.md) and all C++ verifiers in `sprint-p14/`.
