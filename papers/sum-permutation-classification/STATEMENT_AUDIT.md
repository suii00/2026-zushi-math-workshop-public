# Lean Statement & Proof-Status Audit: `SumPerm/` vs. Paper 1

- **Authoritative source:** `papers/sum-permutation-classification/main.tex` (compiled to `main.pdf`, 7 pages, zero errors/undefined citations)
- **Audited Lean project:** `SumPerm/Defs.lean`, `SumPerm/Interval.lean`, `SumPerm/Reflection.lean`, `SumPerm/TwoMatching.lean`, `SumPerm/Main.lean`
- **Toolchain checked:** Lean 4.35.0 (`leanprover/lean4:v4.35.0`), prebuilt Mathlib under `/opt/mathlib`
- **Audit nature (disclosure):** This is an **author-side self-audit**, not an independent third-party review. Before submitting a Prove2Me Mission Proposal, an independent blind read-back (per `.skill/prove2me/references/mission_auditor.md`) should still be performed on the exported statements without showing the paper.

Source fidelity and proof status are reported separately below.

---

## 1. Source Fidelity Matrix

| Source item (`main.tex`) | Lean declaration & location | Verdict | Notes |
|---|---|---|---|
| Eq. (1.1), sum-permutation on $[n]$ | `SumPerm.IsSumPerm` (`SumPerm/Defs.lean:9`) | **Exact match** | Carrier `Fin n` represents $[n]=\{1,\dots,n\}$ via `i ↦ i.val + 1`; `(i.val + 1) + ((π i).val + 1) ∈ S` matches $i + \pi(i) \in S$. |
| Theorem 1.1(i), unique sum-permutation $\forall n \ge 1$ | `SumPerm.HasUniqueSumPerm` (`SumPerm/Defs.lean:13`) | **Exact match** | `∀ n ≥ 1, ∃! π : Equiv.Perm (Fin n), IsSumPerm S π`. |
| Theorem 1.1(ii), Eq. (1.2) $|S \cap (n, 2n]| = 1$ | `SumPerm.HasUniqueInDyadic` (`SumPerm/Defs.lean:17`) & `hasUniqueInDyadic_iff_ncard` (`SumPerm/Defs.lean:55`) | **Exact match** | Both `∃! a, a ∈ S ∧ n < a ∧ a ≤ 2 * n` and `(S ∩ Set.Ioc n (2 * n)).ncard = 1` are proved equivalent. `ncard = 1` automatically implies finiteness (`Set.ncard_eq_one`). |
| Definition 2.1(a)–(c), Eq. (1.3) | `SumPerm.IsCanonicalSeq` (`Defs.lean:21`), `IsCanonicalSet` (`Defs.lean:25`), `IsCanonicalPrefix` (`Defs.lean:29`) | **Exact match (0-indexed convention)** | Paper indexes $(a_i)_{i \ge 1}$ with $a_1 = 2$; Lean indexes `a : ℕ → ℕ` with `a 0 = 2`. Since `IsCanonicalSet` and `IsCanonicalPrefix` use the image `{a i}` (`Set.range a` / `{x | ∃ i ≤ k, a i = x}`), the defined sets are mathematically identical. Also `isCanonicalSet_iff_sdiff` (`Defs.lean:124`) confirms equivalence with $S \setminus \{1\} = \operatorname{range} a$. |
| **Theorem 1.1 (Classification)** | `SumPerm.classification_iff` (`Main.lean:13`) & `classification_iff_ncard` (`Main.lean:21`) | **Exact match** | Explicit premise `hpos : ∀ x ∈ S, 0 < x` faithfully encodes $S \subseteq \mathbb{Z}_{>0}$ in `Set ℕ` (excluding `0 ∈ S`, which would preserve (i)/(ii) while violating `T ⊆ {1}` in (iii)). No extra hypotheses; full 3-way equivalence proved. |
| Example 1.2(a) ($\{2^k : k \ge 1\}$) | `SumPerm.pow_two_hasUniqueSumPerm` (`Main.lean:31`) | **Exact match** | Proves `HasUniqueSumPerm {x : ℕ | ∃ k ≥ 1, x = 2 ^ k}`. |
| Example 1.2(b) ($\{2^k + 1 : k \ge 0\}$) | `SumPerm.pow_two_add_one_hasUniqueSumPerm` (`Main.lean:47`) | **Exact match** | Proves `HasUniqueSumPerm {x : ℕ | ∃ k : ℕ, x = 2 ^ k + 1}`. |
| Example 1.2(c) (mixed words) | — | **Illustrative (not exported)** | Concrete examples of Theorem 1.1; no separate lemma needed. |
| Introductory binary-word bijection and $2^{\aleph_0}$ cardinality remark | — | **Remark (not exported)** | The numbered theorem environments are complete, but this additional bijection/cardinality assertion has no Lean declaration and is not claimed as formalized. |
| Lemma 2.2 ((iii) $\Rightarrow$ (ii)) | `SumPerm.canonicalSet_imp_uniqueInDyadic` (`Interval.lean:34`) | **Exact match** | Same premise and conclusion; no hidden assumptions. |
| Lemma 2.3 (Prefix truncation) | `SumPerm.canonicalPrefix_inter_le` (`Interval.lean:56`) | **Exact match** | Exact endpoints `1 ≤ n'`, `n' < m`, `n' < m' ≤ 2 * n'`, `P ∩ Set.Icc 2 (2 * n')`. |
| Lemma 3.1 (Reflection Lemma) | `SumPerm.reflection_unique` (`Reflection.lean:157`), `reflection_forced_on_upper` (`Reflection.lean:75`), `reflection_structure` (`Reflection.lean:318`) | **Exact match** | Existence & uniqueness (`∃! π, IsSumPerm S π`), upper-block reflection `(π i).val = a - 2 - i.val`, and lower-block restriction to `Fin (a - n - 1)` are all exported (F1 resolved; holds for all `n ≥ 1`). |
| Theorem 3.2 (Sufficiency, recursion (3.1), involution) | `SumPerm.canonicalSet_imp_uniqueSumPerm` (`Reflection.lean:278`), `uniqueSumPerm_involution` (`Reflection.lean:307`), `canonicalSet_reflection_recursion` (`Reflection.lean:345`) | **Exact match** | Uniqueness, involution (`π⁻¹ = π`), and the explicit reflection recursion (3.1) on both `[a - n, n]` and `[1, a - n - 1]` are all exported as top-level theorems (F2 resolved). |
| **Corollary 3.3** ($\det A_n(S) = \sgn(\pi_n) = (-1)^{(n - F(n))/2} \in \{\pm 1\}$) | `sumMatrix` (`Main.lean:65`), `det_sumMatrix_eq_sign` (`Main.lean:71`), `det_sumMatrix_pm_one` (`Main.lean:105`), `det_sumMatrix_eq_neg_one_pow` (`Main.lean:198`) | **Exact match** | `det_sumMatrix_eq_sign` and `det_sumMatrix_eq_neg_one_pow` hold for any `(S, n)` admitting a unique sum-permutation (strictly more general than canonical `S`), proving `Even (n - F(n))` and `det = (-1)^((n - F(n))/2)`. `det_sumMatrix_pm_one` specializes $\det \in \{1, -1\}$ to any canonical `S` and `n ≥ 1`. |
| Lemma 4.1 (Two-Matching Lemma) | `SumPerm.two_matchings_of_extra` (`TwoMatching.lean:153`) | **Exact match** | Exact hypotheses `2 ≤ n`, `IsCanonicalPrefix P a`, `n < a`, `a ≤ 2 * n`, `E ⊆ {2*n - 1, 2*n}`, `∀ x ∈ E, x ∉ P`, `E.Nonempty`; exhibits `π₁ ≠ π₂` both satisfying `IsSumPerm (P ∪ E)`. |
| Theorem 4.2 (Necessity) | `uniqueSumPerm_prefix` (`TwoMatching.lean:208`), `uniqueSumPerm_imp_uniqueInDyadic` (`TwoMatching.lean:332`), `uniqueSumPerm_imp_canonicalSet` (`TwoMatching.lean:352`) | **Exact match** | Both the prefix statement $C(n)$ and the dyadic implication (i) $\Rightarrow$ (ii) are exported without requiring `hpos`; `uniqueSumPerm_imp_canonicalSet` adds `hpos` to match $S \subseteq \mathbb{Z}_{>0}$. |
| Proposition 5.1 ((ii) $\Rightarrow$ (iii)) | `SumPerm.uniqueInDyadic_imp_canonicalSet` (`Interval.lean:92`) | **Exact match** | Exact premise `hpos : ∀ x ∈ S, 0 < x` matching $S \subseteq \mathbb{Z}_{>0}$. |
| Proposition 6.1(a) (Doubling-tree unique prefix) | `exists_canonicalPrefix` (`Main.lean:222`), `canonicalPrefix_unique` (`Main.lean:238`) | **Exact match** | Existence and uniqueness of `P` with `IsCanonicalPrefix P m` for every `m ≥ 2`. |
| Proposition 6.1(b) (Bijection and $|\mathcal{R}_N| = N$) | `canonicalRestrictions` (`Main.lean:297`), `canonicalPrefixOf` (`Main.lean:301`), `canonicalRestrictions_bijOn` (`Main.lean:316`), `canonicalRestrictions_ncard` (`Main.lean:378`), `goodRestrictions_bijOn` (`Main.lean:389`), `goodRestrictions_ncard` (`Main.lean:412`) | **Exact match** | Both the explicit bijection `Set.BijOn canonicalPrefixOf (Set.Ioc N (2 * N)) _` and the exact cardinality `ncard = N` are exported for canonical sets and directly for `{S ⊆ ℤ_{>0} | HasUniqueSumPerm S}` (F3 resolved). |

---

## 2. Detailed Binder, Definition, and Representation Audit

1. **Domain $S \subseteq \mathbb{Z}_{>0}$ (`hpos : ∀ x ∈ S, 0 < x`):**
   - Checked: In `Set ℕ`, `0` is a valid element. Because `(i.val + 1) + ((π i).val + 1) ≥ 2` and `Set.Ioc n (2 * n)` lies in `[2, ∞)` for `n ≥ 1`, membership of `0` in `S` does not affect `HasUniqueSumPerm S` or `HasUniqueInDyadic S`, whereas `IsCanonicalSet S` forbids `0 ∈ S` (since `a i ≥ 2` and `T ⊆ {1}`).
   - Conclusion: Requiring `(hpos : ∀ x ∈ S, 0 < x)` in `classification_iff`, `classification_iff_ncard`, `uniqueInDyadic_imp_canonicalSet`, `uniqueSumPerm_imp_canonicalSet`, and `goodRestrictions_ncard` is **faithful and necessary** (not an extra assumption beyond the paper's $S \subseteq \mathbb{Z}_{>0}$).
2. **Matrix indexing (`sumMatrix`):**
   - `sumMatrix S n` is defined over `ℤ` as `Matrix.of fun i j => if (i.val + 1) + (j.val + 1) ∈ S then (1 : ℤ) else 0`, which is symmetric and matches $A_n(S) = (\mathbf{1}_{i+j \in S})_{1 \le i,j \le n}$ exactly.
   - `Classical.decPred (· ∈ S)` inside `sumMatrix` is propositional-extensionality independent of choice (its value depends only on truth of `(i.val + 1) + (j.val + 1) ∈ S`).
3. **Uses of `Classical.choose`:**
   - In `uniqueInDyadic_imp_canonicalSet` (`Interval.lean:97`): chooses the unique element of `S ∩ (m, 2m]` from `ExistsUnique` — canonical/unique witness.
   - In `canonicalRestrictions_ncard` (`Main.lean:306`): chooses the prefix `f m` from `exists_canonicalPrefix m h`, which is unique by `canonicalPrefix_unique`.
   - No arbitrary or non-canonical witness leaks into any public definition.
4. **No hidden premises or statement weakening:**
   - None of the advertised theorems take intermediate proof steps (`Step`) as hypotheses.
   - In `det_sumMatrix_eq_neg_one_pow`, `n - {i | π i = i}.card` uses `ℕ` subtraction, which cannot underflow because `{i : Fin n | π i = i}.card ≤ (Finset.univ : Finset (Fin n)).card = n`; moreover `Even (n - F(n))` is proved explicitly alongside the sign formula so integer division `/ 2` is exact.

---

## 3. Resolution of Export-Coverage Findings (F1–F3)

No mathematical errors, hidden premises, or statement weakenings were found. All three minor export-coverage findings from the initial pass have now been resolved:

- **F1 (Resolved — `SumPerm.reflection_structure`, `Reflection.lean:318`):** Exports both upper-block reflection `(π i).val = a - 2 - i.val` and lower-block agreement `(π i).val = (π' ⟨i.val, hi⟩).val` directly for any canonical prefix `P` with `S ∩ [2, 2n] = P`.
- **F2 (Resolved — `SumPerm.canonicalSet_reflection_recursion`, `Reflection.lean:345`):** Exports the explicit reflection recursion (3.1) for any canonical set `S`, `n ≥ 1`, and `a ∈ S ∩ (n, 2n]`.
- **F3 (Resolved — `SumPerm.canonicalPrefixOf`, `canonicalRestrictions_bijOn`, `goodRestrictions_bijOn`, `Main.lean:301–412`):** Exports the canonical prefix map `P(m)` and its `Set.BijOn` bijection from `(N, 2N]` onto both `canonicalRestrictions N` and the `HasUniqueSumPerm` restriction set, from which `canonicalRestrictions_ncard` and `goodRestrictions_ncard` follow directly.

Every theorem, lemma, proposition, and corollary in `papers/sum-permutation-classification/main.tex` now has **complete 1-to-1 exported Lean 4 coverage**.

---

## 4. Proof Status and Axiom Verification

### Commands executed

```bash
rm -rf .scratch/build && mkdir -p .scratch/build/SumPerm
export LEAN_PATH="$PWD/.scratch/build:$LEAN_PATH"
for m in Defs Interval Reflection TwoMatching Main; do
  lean -o ".scratch/build/SumPerm/$m.olean" "SumPerm/$m.lean"
done
rg -n '\b(sorry|axiom|admit)\b' SumPerm/
```

### Observed results

- **Compilation:** All 5 modules (`Defs`, `Interval`, `Reflection`, `TwoMatching`, `Main`) compiled cleanly from scratch in ~5.7 s with **0 errors** and **0 warnings**.
- **Hole/axiom scan:** **0 occurrences** of `sorry`, `axiom`, or `admit` in `SumPerm/`.
- **`#print axioms` output** (verified via `lean --stdin` importing `SumPerm.Main`):
  - `SumPerm.uniqueSumPerm_involution`: `[propext, Quot.sound]`
  - All other exported theorems (`classification_iff`, `classification_iff_ncard`, `pow_two_hasUniqueSumPerm`, `pow_two_add_one_hasUniqueSumPerm`, `canonicalSet_imp_uniqueSumPerm`, `reflection_unique`, `reflection_structure`, `canonicalSet_reflection_recursion`, `two_matchings_of_extra`, `uniqueSumPerm_imp_canonicalSet`, `det_sumMatrix_eq_sign`, `det_sumMatrix_pm_one`, `det_sumMatrix_eq_neg_one_pow`, `exists_canonicalPrefix`, `canonicalPrefix_unique`, `canonicalRestrictions_bijOn`, `canonicalRestrictions_ncard`, `goodRestrictions_bijOn`, `goodRestrictions_ncard`): `[propext, Classical.choice, Quot.sound]`
  - **No `sorryAx`, no custom axioms, no unverified external assumptions.**
- **Prove2Me toolchain note:** The original five modules and the exact generated upload text were subsequently verified on **Lean 4.33.1 / Mathlib `0df444a`** using the preinstalled `/opt/lean.orig` + `/opt/mathlib.orig` environment. No API downgrade is needed: keep `Set.mem_ofPred_eq`, `Set.InjOn.ncard_image`, and `push Not` unchanged. Run `bash papers/sum-permutation-classification/prove2me/verify_generated_v4_33_1.sh`; it checks all 4 definition bundles, 29 theorem stubs, 29 solutions, and the 29/29 elaborated-type diff.
