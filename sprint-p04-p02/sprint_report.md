# Sprint 3 Report: Problem 04 & Problem 02 Non-Regularity + Lean 4 Formalization

- **Target Problems**: Problem 04 (3-heap Nim with a Pass: non-regularity of `PassP04Lang`) and Problem 02 (4-heap Gale's Nim / 3-parameter Grundy slice `G_2(b,c)`)
- **Sprint Window**: 2026-12-08 00:33 JST – ~01:55 JST (RESEARCH_PLAN.md §8.2 Deep Sprint mode, no scheduled tasks)
- **Overall Verdict**: **Unconditional non-regularity of P04 and P02 remains OPEN** (AI literature check through Dec 2026; human literature verification pending, so novelty is not claimed). No full counterexample/proof package (`p04_nonreg_total.zip`) was produced; we exit cleanly with a **§8.3-audited, zero-`sorry`, standard-axiom Lean 4.36 formalization package (7 modules, 22 build jobs)**, written + machine-checked proofs of the exact row-9 period-10 formula (stated without proof in Low–Chan 2015) and DFA lower-bound machinery, Zero-Charge Maya Shift-Register / Antipodal Dipole structural observations, and an explicit map of the remaining open barrier.

---

## 1. Strategic Verdict: P04 vs. P02 & Literature Status

1. **Both P04 and P02 non-regularity remain OPEN through Dec 2026.**
   - Prior results cover only small fixed slices (e.g., `a ≤ 4` in P04; small fixed parameters in P02), which are 2-automatic.
   - Citation check: `arXiv:1204.3222` is Morrison–Friedman–Landsberg (2011, *Chaos*); it does **not** contain proved asymptotic slopes, cones, or non-periodicity proofs.
   - Regularity of the full 3D losing-position language is invariant under MSB-first vs. LSB-first encodings and leading-zero conventions (mechanized in `PassNimDef.lean`).
2. **P04 sharply dominates P02 as the non-regularity attack target.**
   - In P04, single-row odd periods escalate rapidly (`1 → 5 → 15 → 45 → 225 → 675 → 3,375` by `b = 77`, with post-onset LSB indicator counts reaching `4,117` at `b = 64`).
   - In P02, the slice `G_2(b, c)` mirrors P04's Maya mechanism at a markedly slower/noisier rate (`odd_part` progression `1 → 3 → 9 → 27` through `b = 74`), and higher slices `G(3..8, b, c)` appear slaved to `G_2`.

---

## 2. Verified Lean 4.36 Formalization (`sprint-p04-p02/lean/`)

Built under `leanprover/lean4:v4.36.0` (no Mathlib, zero `sorry`, zero `native_decide`, zero non-standard axioms). Verified via `lean-lsp` (`lean_build`: `"Build completed successfully (22 jobs)."`, `errors: []`, 0 warnings) and §8.3 adversarial audit (`p04-verifier-1`: **PASS**, followed by additive theorems verified via `lean_build` + `lean_verify` with `scan_source: true` yielding `trust: "standard"`, `non_standard_axioms: []`, `axioms: ["propext", "Classical.choice", "Quot.sound"]` or subset).

| Module | Key Verified Definitions & Theorems | Attribution / Scope Note (Novelty Pending Human Check) |
|---|---|---|
| `Regularity.lean` | `not_regular_of_separating_family`, `not_regular_of_triangular_separating_family`, `Regular.reverse` (`reverse_pow2`), `Regular.inter`, `Regular.preimage_flatMap` | Reusable Myhill–Nerode / DFA closure infrastructure |
| `PassNimDef.lean` | `PassNim.Losing`, `PassNim.losingB_eq_true_iff`, `PassNim.losing_false_iff_xor_zero`, `PassNim.PassP04Lang`, `PassNim.PassP04LangLSB`, `PassNim.regular_passP04Lang_iff_lsb`, `PassNim.regular_passP04Lang_iff_nonempty` | Exact MSB/LSB language equivalence matching baseline `PassGame.lean` / `PassWords.lean` |
| `PassComplement.lean` | `PassNim.F`, `PassNim.losing_true_iff_eq_F`, `PassNim.F_symm` | Constructive 3rd-coordinate greedy mex map `F(a, b)` for `Losing a b c = true` |
| `PassSymmetry.lean` | `PassNim.F_involution`, `PassNim.F_inj_right`, `PassNim.F_inj_left`, `PassNim.F_surj_right`, `PassNim.mex_le_length`, `PassNim.F_le_add_succ`, `PassNim.F_sub_le`, `PassNim.abs_F_sub_le`, `PassNim.F_eq_iff_cyclic` | Bijectivity, Lipschitz/mex bound `\|F a b - b\| ≤ a + 1`, cyclic characterization |
| `RowPeriodLB.lean` | `PassNim.regular_rowLangLSB_of_regular_passP04`, `PassNim.lsb_indicator_card_bound`, `PassNim.lsb_row_indicator_card_bound`, `PassNim.row_odd_period_prime_power_lb`, `PassNim.row_odd_period_prime_power_lb_dfa` (`p ^ α ≤ Q`) | Bridges odd-period prime powers `p^α` and LSB indicator cardinalities directly to global DFA state count `Q` |
| `PassRow9.lean` | `PassNim.row_lt_10_eq_gRow`, `PassNim.row9_formula` (`∀ b ≥ 22, F 9 b = b + delta9 b`), `PassNim.passP04_lsb_dfa_states_ge_five` (`5 ≤ Q_LSB`), `PassNim.passP04_dfa_states_ge_three` (`3 ≤ Q_MSB`), `PassNim.F_zero_odd`, `PassNim.F_zero_even`, `PassNim.F_one_ge_three`, `PassNim.F_diag_ge_three`, `PassNim.F_odd_succ`, `PassNim.F_odd_succ_saturates` | **Attribution note**: Low & Chan (2015, *Integers* 15, `#G2`) stated the `s = 9` period-10 list without written proof; formalized an explicit inductive proof (`row9_formula`) and its bridge to DFA lower bounds, plus exact boundary identities (including saturation of `\|F(a,b)-b\| = a+1` at `F(2k+1, 2k+2) = 0`) |
| `PassSlenderRay.lean` | `PassNim.ray_pumping_progression`, `PassNim.binary_ray_quasi_periodic_of_regular` | Formalizes DFA pumping constraints along binary-rational rays |

---

## 3. Structural & Computational Findings (C++ Track, Spot-Checked PASS)

All C++ probes were cross-checked by independent §8.3 audit (`p04-verifier-1`):

1. **Row Odd-Period & Indicator Ladder (`p04_51_70_exact.cpp`, `p04_deep_ladder.cpp`)**:
   - Observed P04 row period / onset escalation:
     - `b = 9`: `onset = 20`, `period = 10 = 2^1 * 5` (proved `∀ b ≥ 22` in `PassRow9.lean`)
     - `b = 27`: `onset = 4849`, `period = 1920 = 2^7 * 15`
     - `b = 35`: `onset = 51320`, `period = 46080 = 2^10 * 45`
     - `b = 37`: `onset = 261199`, `period = 230400 = 2^10 * 225`
     - `b = 41`: `onset = 1506680`, `period = 921600 = 2^12 * 225`
     - `b = 50`: `onset = 1980802`, `period = 921600 = 2^12 * 225`, `inds = 4024`
     - `b = 64`: `onset = 9312239`, `period = 3686400 = 2^14 * 225`, `inds = 4117`
     - `b = 70`: `onset = 19994482`, `period = 3686400 = 2^14 * 225`
     - `b = 73`: `period = 11059200 = 2^14 * 675` (`u_73 = 3^3 * 5^2`)
     - `b = 77`: `period = 55296000 = 2^14 * 3375` (`u_77 = 3^3 * 5^3`)
     - `b = 78`: `a_sync ≤ 149126400`, `period = 55296000`
   - **Mechanism**: Zero-Charge Maya Shift-Register & Antipodal Dipole dynamics at `b = 2K - 1`. Combined with `row_odd_period_prime_power_lb_dfa`, unbounded `p^α ∣ u_b` would yield an immediate non-regularity proof—**if** one could establish `sup_b max_{p^α ∥ u_b} p^α = ∞` (or unbounded post-onset indicator count).
2. **Diagonal Spike Refutation & 2D / Ray Geometry (`p04_diag8_deep.cpp`, `p04_box_max.cpp`, `p04_48k_rays.cpp`, `p04_2sync_test.cpp`, `p04_angle2_search.cpp`)**:
   - The `F(a, a + 8)` anomaly along `a = 320t + 62` does **not** grow unboundedly: it caps at `32` (`t = 38, a = 12222`) and locks into period `3840` through `2,097,151`.
   - `F(2^{k-1}, 3 * 2^{k-1}) / 2^{k-1}` dips `3.494141 → 2.619629` at `k = 12` (`a = 2048, b = 6144`) before returning to `3.506104` at `k = 13`, driven by Band 2 / Mirror 2 boundary motion near `b*(a) ≈ M(a)`.
   - 2-synchronized finite-depth checks find `77/77` distinct 1D patches for `b*(a)` and `154/155` for `F(a, 2a)` at `L = 6, k = 6`, and `174/174` distinct 2D MN patches at `L = 4, k = 6`.
3. **Problem 02 Comparison (`p02_g2_deep.cpp`, `p02_g2_deep25.cpp`, `p02_g2_ind.cpp`)**:
   - Explained `G(a, 2a, 3a) = 1` via Fibbinary numbers.
   - `G_2(b, c)` shows `odd_part` progression `1 → 3 (b = 9) → 9 (b = 37) → 27 (b = 39..74)`, with `b = 74` reaching `onset = 9049549`, `period = 3538944`. Note that `I_{x,d} = 24,816` at `b = 48` was measured over the **pre-onset transient window** `c ∈ [2^21, 2^22)`, unlike P04's strictly **post-onset** `4,117` at `b = 64`.

---

## 4. Exact Open Frontier (Why Unconditional Non-Regularity Stopped Here)

- **Wave 4 synthesis (`p04_wave4_check.cpp`)**: Proving `u_b → ∞` (or infinite MN rank along 2D rays/strips) hits the **`[0, a)^2` greedy-mex / Maya dipole-spectrum barrier**.
  - Specifically, low-bit boundary predicates `(P(0), P(1))` alone capture at most `4` pairs; the observed explosion to `4,117` (and higher) indicator signatures comes from `n ≥ 2` tail dynamics driven by periodic hole spectra inherited from all smaller rows `P_{<b}`.
  - Every finite row `b ≤ 78` still eventually becomes purely periodic (merely with astronomically long transients and odd periods divisible by `5^3`, `3^3`).
- **Next concrete steps if continuing after Sprint 3**:
  1. Target a mechanism proving an *infinitely often* coprime odd prime-power factor entering the Maya dipole cycle (so `max_{p^α ∥ u_b} p^α → ∞` triggers `row_odd_period_prime_power_lb_dfa` directly), **or**
  2. Prove non-automaticity of an auxiliary projection (e.g., `b*(a)` or Band/Mirror ridge) directly via `PassSlenderRay` / `Regular.preimage_flatMap` once `[0, a)^2` interference along that locus is bounded.
