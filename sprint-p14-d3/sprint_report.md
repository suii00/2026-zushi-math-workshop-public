# Priority 3 Deep Sprint Report: Problem 14 ($\delta(G) \ge 3$, Girth $\ge 5$) Good Edge-Labeling

- **Target Theorem**: *Does every planar graph of girth $\ge 5$ and $\delta(G) \ge 3$ admit a good edge-labeling?*
- **Sprint Folder**: `sprint-p14-d3/` + Lean 4.36 addition [EdgeSplitType2.lean](../lean/problem14-cut-reductions/EdgeSplitType2.lean)
- **Overall Verdict**: **OPEN (No Theorem Yet; Unreachable Residual Isolated by No-Go Theorem)**. In a discharging proof, no theorem follows until every remaining configuration closes. We proved **Candidate A (5-Band Edge-Split Type-2 Absorption)** and formalized it in Lean 4.36 (`Problem14.edge_split_type2_absorption`), closed numerous configurations from `sprint-p14/` on C++, and proved the **Black-Box No-Go Theorem** showing that the **3 remaining residual case families lie outside the reach of unmodified-$G_1$ local cuts**.

---

## 1. New General Cut & Impossibility Theorems (§8.3 Audited `PASS`)

1. **Candidate A — 5-Band Edge-Split Type-2 Absorption** (`F₁⁻ < H⁻ < E(G₁) < H⁺ < F₁⁺`):
   - Strictly generalizes and unifies `Type2Absorption` ($W^+ = \emptyset$) and `Lemma 3B` ($V_2 = \emptyset$).
   - **Mathematical Proof & Checker Verification**: §8.3-audited `PASS` in [proof_delta3_complete.md](proof_delta3_complete.md) §2.2. Per-configuration checks in [p14d3_gap24_leftovers.cpp](p14d3_gap24_leftovers.cpp) (`4d-i + F3`: `414/414` and `1089/1089`) exhaustively check the deterministic `Lemma 3`/`CandAChecker` sufficient conditions over all enumerated planar chord sets × all non-crossing partitions (`FAIL=0`), whereas `AdvG1=2900/2900`, `AdvG1=5900/5900`, and [p14d3_cut_verify_all2.cpp](p14d3_cut_verify_all2.cpp) (`500/500`, `900/900`) are **non-exhaustive random adversarial sanity checks** of the C++ checker on sampled outer graphs $G_1$ (NOT exhaustive proof checks).
   - **Lean 4.36 Machine Verification**: Formalized in [EdgeSplitType2.lean](../lean/problem14-cut-reductions/EdgeSplitType2.lean) (`Problem14.edge_split_type2_absorption`, 3,343 lines, no Mathlib, zero `sorry`, zero `native_decide`, zero `maxHeartbeats` overrides).
     - `lean_build`: `Build completed successfully (16 jobs).` (0 errors, 0 warnings)
     - `lean_verify` (`scan_source: true`): `trust: "standard"`, `non_standard_axioms: []`, `axioms: ["propext", "Classical.choice", "Quot.sound"]`.

2. **Black-Box No-Go Theorem** ([proof_delta3_complete.md](proof_delta3_complete.md) §2.3):
   - **Part (i)**: On unmodified $G_1 = G[(V \setminus V(H)) \cup V_2]$, whenever a Type-1 boundary vertex $w \in V_1(H)$ (ext neighbor $a_w$) is adjacent in $H$ to $v \in V_2(H)$ and $a_w, v$ are connected by a path of length $\ge 2$ in $G_1$, **no** contiguous-$E(G_1)$ band scheme (and no arbitrary interleaving when $G_1$ has two internally disjoint length-2 $a_w$–$v$ paths) can guarantee a good extension.
   - **Part (ii)**: Modifying $G_1$ by adding edge-repair edges $E_{\mathrm{rep}} = \{(a_w, v)\}$ solves single-segment cycles (`500/500` on `1a`, `1b`, and `Gap 3` `(2,3)`/`(0,1)`), but is blocked as a standalone $\delta \ge 3$ closure when $\mathrm{dist}_{G_1}(a_w, v) = 3$ (creating a $C_4$), when $V_0 \cup V_1$ removal drops $\deg_{G_1}(b) < 3$, or on multi-edge T1–T2 clusters (`1c`, `1d`).

---

## 2. Newly Closed Configurations & Discharging Refinements

All C++/Python checks below were re-run cleanly (`-O2`) during §8.3 audit (`proof_delta3_complete.md` §3):

1. **Discharging Refinements & Prior Caveats Eliminated**:
   - **Phase 1 $7^+$-face refinement**: V1 ($t_1(v)=0$) and V2 ($d \ge 5$) each send $+1/2$ to incident $7^+$-faces, plus $(3^8)$–$(3^{11})$ (`21/21`, `58/58`, `151/151`, `397/397` L3) and `(4,3^4)` adj/opp `(4,3^6)`-7-faces (`77/77`, `331/331` L3+L3C), closing the $7^+$-face deficit (including `(5^+, 3^6)` where $\mathrm{ch}_1 \ge 8/5 > 3/2$).
   - **`B1-strong`** (`(12,14)` with `f_1, f_2, f_4`): Closed via pure 1-island L3+L3C (`14` chord sets, `380/380`, `FAIL=0`), eliminating the `Type-2 b(12)` caveat.
   - **`R16b` & `R17` (`Sea 2`)**: Pure 1-island L3+L3C (`135/135`, `84/84`) + `R16b` Embedding A (`25/25`, `14/14`, `25/25`), eliminating the Embedding A caveat.
   - **`C1` eliminated**: Closed with its second needy face $P_2 = (4,3^4)$ on `(0,7)` and `(1,5)` (`845/845`, `1049/1049`, `FAIL=0`). Also closed `A2a` (`1005/1005`), `Crowded (4,4,3,4,3)` (`269/269`), and `H12-6face-end` (`300/300`).
2. **Gap 1–4 Closures (0 single-vertex homomorphic IDs possible across verified configs)**:
   - **Gap 4 (`4a–4e`)** verified reducible in C++ across all enumerated planar chord sets × non-crossing partitions (`FAIL=0`) for all **neutral** `(4,4,3,3,3)` and `(4,4,3,3,3,3)` `(4,4)`-neighbors (and shared `deg(14)=4` in `4c-iii/iv`): `4a-i..iii` (`1827, 4764, 6966`), `4b-i..ii` (`1005, 2774`), `4c-i..iv` (`1812, 7365, 4784, 12080`), `4d-i` via `CandA` (`414/414`, `1089/1089`; random-$G_1$ sanity checks `AdvG1=2900/2900`, `5900/5900`), `4d-ii/adj` (`1095, 2987, 269`), `4e` (`2365, 2425, 6774, 2273, 6329, 4094`).
   - **Gap 2**: All 12 non-T1–T2 mixed 5/6-face surrounds `G2-1a..h`, `G2-2a..b`, `G2-3a..b` closed (`FAIL=0`, up to `10867/10867` L3).
   - **Gap 1 & Gap 3**: Closed `1d` unique neutral 5-face `H20` ring (`2400/2400`, `0` dirty), clean `H20` rings for `1b` (`2606/2606`) & `1c` (`2375/2375`), `1b` homomorphic `8=11`/`9=10` (`18/18`, `9/9`), `1a` `F_L=(4,3,4,4,3)+F78` (`269/269`) & `8=11` (`13/13`), and Gap 3 with `(4,3^5)`-6-faces (`4013/4013`, `576/576`, `1538/1538`).

---

## 3. Remaining Residual Case Families Beyond the Black-Box No-Go Wall (Discharging Incomplete)

1. **Subcase 1 (Gap 1 & Consecutive $7^+$-Face Boundary)**: `1b` `H20` (`15/16` dirty), `1c` `H20` (`8/9` dirty), `1d` (`6`-face/positive/$7^+$-face $F_L, F_R$), `1a` (`F_L=(4,3,4,4^+/5^+,3)` with T1–T2, or `(3,5)`/$7^+$-face on `(0,1,7)`).
2. **Subcase 2 (Gap 3)**: Low-surplus 5/6-faces ($0 < \mathrm{ch}_1 < 1/2$, total $5^+$-bonus $< 1/2$) bordered by 4 all-5-face neutral surrounds (`H15` `16/16` and `21/21` dirty; `H14` `10/10, 11/11, 12/12` dirty) or mixed T1–T2 6-faces (`100` SA fails on `(4,4,3^4)`-6-face).
3. **Subcase 3 (Gap 2 / Gap 4 Outer-Face T1–T2 Boundary)**: Outer `(4,4,3,3,3)`/`(4,4,3^4)`-6-face creating T1–T2 adjacency at its outer 4-vertex (Gap 2), plus unverified positive-5-face `(4,4)`-neighbors in Gap 4 (`4a, 4b, 4d, 4e` and `4c` `deg(15)>=4`/`deg(16)>=4`/6-face).

---

## 4. Key Artifacts

- Proof & Complete Discharging Ledger (§8.3 `PASS`): [proof_delta3_complete.md](proof_delta3_complete.md)
- Routes & Log: [routes_and_lit.md](routes_and_lit.md)
- Lean 4.36 Candidate A Formalization: [EdgeSplitType2.lean](../lean/problem14-cut-reductions/EdgeSplitType2.lean), [lakefile.toml](../lean/problem14-cut-reductions/lakefile.toml)
