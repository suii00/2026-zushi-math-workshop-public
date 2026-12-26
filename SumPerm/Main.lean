import SumPerm.TwoMatching
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace SumPerm

/-- **Theorem 1 (Main Classification)**: for any set `S ⊆ ℤ_{>0}` (modeled as `S : Set ℕ`
with `∀ x ∈ S, 0 < x`), the following three conditions are equivalent:
  (i)   `HasUniqueSumPerm S`: for every `n ≥ 1`, there is a unique permutation `π` of `[n]`
        with `i + π(i) ∈ S` for all `i ∈ [n]`;
  (ii)  `HasUniqueInDyadic S`: for every `n ≥ 1`, `|S ∩ (n, 2n]| = 1`;
  (iii) `IsCanonicalSet S`: `S = {a₀, a₁, ...} ∪ T` with `T ⊆ {1}`, `a₀ = 2`,
        and `a_{i+1} ∈ {2aᵢ - 1, 2aᵢ}` for all `i`. -/
theorem classification_iff {S : Set ℕ} (hpos : ∀ x ∈ S, 0 < x) :
    (HasUniqueSumPerm S ↔ HasUniqueInDyadic S) ∧
    (HasUniqueInDyadic S ↔ IsCanonicalSet S) := by
  refine ⟨⟨uniqueSumPerm_imp_uniqueInDyadic, fun h =>
      canonicalSet_imp_uniqueSumPerm (uniqueInDyadic_imp_canonicalSet hpos h)⟩,
    ⟨uniqueInDyadic_imp_canonicalSet hpos, canonicalSet_imp_uniqueInDyadic⟩⟩

/-- Equivalent formulation of Theorem 1 using `Set.ncard` for `|S ∩ (n, 2n]| = 1`. -/
theorem classification_iff_ncard {S : Set ℕ} (hpos : ∀ x ∈ S, 0 < x) :
    (HasUniqueSumPerm S ↔ ∀ n ≥ 1, (S ∩ Set.Ioc n (2 * n)).ncard = 1) ∧
    ((∀ n ≥ 1, (S ∩ Set.Ioc n (2 * n)).ncard = 1) ↔ IsCanonicalSet S) := by
  rw [← hasUniqueInDyadic_iff_ncard]
  exact classification_iff hpos

/-! ### Concrete canonical families -/

/-- Special case `ε ≡ 0` (recovering Z.-W. Sun, *J. Algebraic Combin.* 2021, Theorem 1.2):
for `S = {2^k : k ≥ 1}`, there is a unique sum-permutation for every `n ≥ 1`. -/
theorem pow_two_hasUniqueSumPerm :
    HasUniqueSumPerm {x : ℕ | ∃ k ≥ 1, x = 2 ^ k} := by
  apply canonicalSet_imp_uniqueSumPerm
  refine ⟨fun i => 2 ^ (i + 1), ∅, IsCanonicalSeq.pow_two, Set.empty_subset _, ?_⟩
  rw [Set.union_empty]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k - 1, by congr 1; omega⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i + 1, by omega, rfl⟩

/-- Special case `ε ≡ 1` (new infinite family):
for `S = {2^k + 1 : k ≥ 0} = {2, 3, 5, 9, 17, ...}`, there is a unique sum-permutation
for every `n ≥ 1`. -/
theorem pow_two_add_one_hasUniqueSumPerm :
    HasUniqueSumPerm {x : ℕ | ∃ k : ℕ, x = 2 ^ k + 1} := by
  apply canonicalSet_imp_uniqueSumPerm
  have hseq : IsCanonicalSeq (fun i => 2 ^ i + 1) := by
    refine ⟨rfl, fun i => Or.inl ?_⟩
    dsimp only
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2]
    omega
  refine ⟨fun i => 2 ^ i + 1, ∅, hseq, Set.empty_subset _, ?_⟩
  rw [Set.union_empty]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩

/-! ### Corollary 3: Determinant of the sum-indicator matrix is `±1` -/

/-- The `n × n` integer indicator matrix `A_n(S)` with `(i, j)`-entry `1` iff
`(i + 1) + (j + 1) ∈ S`, and `0` otherwise. -/
noncomputable def sumMatrix (S : Set ℕ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  letI := Classical.decPred (· ∈ S)
  Matrix.of fun i j => if (i.val + 1) + (j.val + 1) ∈ S then (1 : ℤ) else 0

/-- Corollary 3 (exact sign): if `π` is the unique sum-permutation of `S` on `Fin n`,
then `det (sumMatrix S n) = sign π`. -/
theorem det_sumMatrix_eq_sign {S : Set ℕ} {n : ℕ} {π : Equiv.Perm (Fin n)}
    (huniq : ∃! σ : Equiv.Perm (Fin n), IsSumPerm S σ) (hπ : IsSumPerm S π) :
    (sumMatrix S n).det = (Equiv.Perm.sign π : ℤ) := by
  classical
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single π]
  · have hprod : (∏ i : Fin n, sumMatrix S n (π i) i) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      have hmem : ((π i).val + 1) + (i.val + 1) ∈ S := by
        rw [add_comm]
        exact hπ i
      simp [sumMatrix, hmem]
    rw [hprod, Units.smul_def, zsmul_eq_mul, mul_one, Int.cast_id]
  · intro σ _ hne
    have hnot : ¬ IsSumPerm S σ := by
      intro hσ
      rcases huniq with ⟨τ, _, hτ⟩
      exact hne ((hτ σ hσ).trans (hτ π hπ).symm)
    unfold IsSumPerm at hnot
    push Not at hnot
    rcases hnot with ⟨i, hi⟩
    have hzero : sumMatrix S n (σ i) i = 0 := by
      have hi' : ((σ i).val + 1) + (i.val + 1) ∉ S := by
        rwa [add_comm]
      simp [sumMatrix, hi']
    have hprod : (∏ j : Fin n, sumMatrix S n (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    rw [hprod, smul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ π) hmem

/-- Corollary 3 (`det ∈ {-1, 1}`): for every canonical set `S` and every `n ≥ 1`,
`det (sumMatrix S n) = 1 ∨ det (sumMatrix S n) = -1`. -/
theorem det_sumMatrix_pm_one {S : Set ℕ} (hS : IsCanonicalSet S) {n : ℕ} (hn : 1 ≤ n) :
    (sumMatrix S n).det = 1 ∨ (sumMatrix S n).det = -1 := by
  have huniq := canonicalSet_imp_uniqueSumPerm hS n hn
  rcases huniq with ⟨π, hπ, hπ_uniq⟩
  rw [det_sumMatrix_eq_sign ⟨π, hπ, hπ_uniq⟩ hπ]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

/-! ### Corollary 3 (refined): Fixed-point sign formula `det A_n(S) = (-1)^((n - F(n))/2)` -/

/-- For any involution `π` on a finite type `α`, the number of moved points
`M = #{x | π x ≠ x}` is even and `sign π = (-1)^(M / 2)`. -/
lemma involution_sign_eq_neg_one_pow {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ m : ℕ, ∀ π : Equiv.Perm α,
      (Finset.univ.filter (fun x => π x ≠ x)).card = m →
      (∀ x, π (π x) = x) →
      Even m ∧ (Equiv.Perm.sign π : ℤ) = (-1 : ℤ) ^ (m / 2) := by
  intro m
  refine Nat.strongRecOn m ?_
  intro m ih π hm hinv
  set M := Finset.univ.filter (fun x => π x ≠ x) with hM_def
  by_cases hm0 : m = 0
  · subst hm0
    have hpi1 : π = 1 := by
      ext x
      by_contra hne
      have hxM : x ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩
      have hpos : 0 < M.card := Finset.card_pos.mpr ⟨x, hxM⟩
      omega
    rw [hpi1, map_one]
    exact ⟨⟨0, rfl⟩, rfl⟩
  · have hM_ne : M.Nonempty := Finset.card_pos.mp (by omega)
    rcases hM_ne with ⟨a, haM⟩
    have ha_ne : π a ≠ a := (Finset.mem_filter.mp haM).2
    set b := π a with hb_def
    have hab : a ≠ b := ha_ne.symm
    have hpb : π b = a := hinv a
    have hbM : b ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ b, by rw [hpb]; exact hab⟩
    let σ : Equiv.Perm α := Equiv.swap a b * π
    have hσ_a : σ a = a := by
      simp [σ, Equiv.Perm.mul_apply, ← hb_def]
    have hσ_b : σ b = b := by
      simp [σ, Equiv.Perm.mul_apply, hpb]
    have hσ_other : ∀ x, x ≠ a → x ≠ b → σ x = π x := by
      intro x hxa hxb
      have hpxa : π x ≠ a := fun h => hxb (by rw [← hinv x, h, ← hb_def])
      have hpxb : π x ≠ b := fun h => hxa (π.injective h)
      simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hpxa hpxb]
    have hσ_inv : ∀ x, σ (σ x) = x := by
      intro x
      by_cases hxa : x = a
      · subst hxa; rw [hσ_a, hσ_a]
      · by_cases hxb : x = b
        · subst hxb; rw [hσ_b, hσ_b]
        · have hpxa : π x ≠ a := fun h => hxb (by rw [← hinv x, h, ← hb_def])
          have hpxb : π x ≠ b := fun h => hxa (π.injective h)
          rw [hσ_other x hxa hxb, hσ_other (π x) hpxa hpxb, hinv x]
    set M' := Finset.univ.filter (fun x => σ x ≠ x) with hM'_def
    have hM'_eq : M' = (M.erase a).erase b := by
      ext x
      simp only [M', M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hxa : x = a
      · subst hxa; simp [hσ_a]
      · by_cases hxb : x = b
        · subst hxb; simp [hσ_b]
        · simp [hσ_other x hxa hxb, hxa, hxb]
    have hb_erase : b ∈ M.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbM⟩
    have hcard' : M'.card + 2 = m := by
      rw [hM'_eq, Finset.card_erase_of_mem hb_erase, Finset.card_erase_of_mem haM]
      have h2 : 2 ≤ M.card := by
        have : ({a, b} : Finset α) ⊆ M := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hpair : ({a, b} : Finset α).card = 2 := Finset.card_pair hab
        exact hpair ▸ Finset.card_le_card this
      omega
    obtain ⟨hEven', hSign'⟩ := ih M'.card (by omega) σ rfl hσ_inv
    have hpi_eq : π = Equiv.swap a b * σ := by
      simp [σ, ← mul_assoc]
    have hsign_pi : (Equiv.Perm.sign π : ℤ) = -(Equiv.Perm.sign σ : ℤ) := by
      rw [hpi_eq, map_mul, Equiv.Perm.sign_swap hab]
      simp
    refine ⟨?_, ?_⟩
    · rcases hEven' with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩
    · rw [hsign_pi, hSign']
      have hdiv : m / 2 = M'.card / 2 + 1 := by omega
      rw [hdiv, pow_succ]
      simp

/-- **Corollary 3 (explicit fixed-point formula)**: for the unique sum-permutation `π`
of `S` on `Fin n`, letting `F(n) = #{i : Fin n | π i = i}` be the number of fixed points,
`n - F(n)` is even and `det A_n(S) = (-1)^((n - F(n)) / 2)`. -/
theorem det_sumMatrix_eq_neg_one_pow {S : Set ℕ} {n : ℕ} {π : Equiv.Perm (Fin n)}
    (huniq : ∃! σ : Equiv.Perm (Fin n), IsSumPerm S σ) (hπ : IsSumPerm S π) :
    Even (n - (Finset.univ.filter (fun i : Fin n => π i = i)).card) ∧
    (sumMatrix S n).det =
      (-1 : ℤ) ^ ((n - (Finset.univ.filter (fun i : Fin n => π i = i)).card) / 2) := by
  have hinv_eq : π⁻¹ = π := uniqueSumPerm_involution huniq hπ
  have hinv : ∀ i : Fin n, π (π i) = i := by
    intro i
    calc π (π i) = π (π⁻¹ i) := by rw [hinv_eq]
      _ = i := Equiv.apply_symm_apply π i
  have hcard :
      (Finset.univ.filter (fun i : Fin n => π i ≠ i)).card =
        n - (Finset.univ.filter (fun i : Fin n => π i = i)).card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => π i = i)
    simp only [Finset.card_univ, Fintype.card_fin, ← ne_eq] at hsum
    omega
  obtain ⟨hEven, hSign⟩ := involution_sign_eq_neg_one_pow _ π hcard hinv
  rw [det_sumMatrix_eq_sign huniq hπ]
  exact ⟨hEven, hSign⟩

/-! ### Remark 2: Doubling tree and exact count `N` of canonical restrictions to `[2, 2N]` -/

/-- Every integer `m ≥ 2` is the maximum of a canonical prefix (existence in the doubling tree). -/
lemma exists_canonicalPrefix : ∀ m : ℕ, 2 ≤ m → ∃ P : Set ℕ, IsCanonicalPrefix P m := by
  intro m
  refine Nat.strongRecOn m ?_
  intro m ih hm
  by_cases hm2 : m = 2
  · subst hm2
    exact ⟨{2}, IsCanonicalPrefix.singleton_two⟩
  · let p := (m + 1) / 2
    have hp_lt : p < m := by omega
    have hp_ge2 : 2 ≤ p := by omega
    have hstep : m = 2 * p - 1 ∨ m = 2 * p := by omega
    obtain ⟨P', hP'⟩ := ih p hp_lt hp_ge2
    exact ⟨insert m P', hP'.insert_next hstep⟩

/-- Every integer `m ≥ 2` is the maximum of a *unique* canonical prefix
(each `m ≥ 3` has the unique parent `(m + 1) / 2` in the doubling tree `a ↦ {2a - 1, 2a}`). -/
lemma canonicalPrefix_unique (m : ℕ) :
    ∀ P₁ P₂ : Set ℕ,
      IsCanonicalPrefix P₁ m → IsCanonicalPrefix P₂ m → P₁ = P₂ := by
  refine Nat.strongRecOn m ?_
  intro m ih P₁ P₂ h₁ h₂
  by_cases hm2 : m ≤ 2
  · have hm_eq : m = 2 := by
      have := h₁.ge_two_of_mem h₁.max_mem
      omega
    subst hm_eq
    have hsingleton : ∀ {P : Set ℕ}, IsCanonicalPrefix P 2 → P = {2} := by
      intro P hP
      ext x
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hx
        have hge := hP.ge_two_of_mem hx
        have hle := hP.le_max hx
        omega
      · rintro rfl; exact hP.two_mem
    rw [hsingleton h₁, hsingleton h₂]
  · have hparent : ∀ {P : Set ℕ}, IsCanonicalPrefix P m →
        IsCanonicalPrefix (P \ {m}) ((m + 1) / 2) := by
      intro P hP
      rcases hP with ⟨a, k, ha, hak, rfl⟩
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        subst hk0'
        rw [ha.1] at hak
        omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hstep : m = 2 * a k' - 1 ∨ m = 2 * a k' := by
        rw [← hak]; exact ha.2 k'
      have hap : a k' = (m + 1) / 2 := by rcases hstep with h | h <;> omega
      refine ⟨a, k', ha, hap, ?_⟩
      ext x
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hne⟩
        refine ⟨i, ?_, rfl⟩
        by_contra hgt
        have hi_eq : i = k' + 1 := by omega
        exact hne (by rw [hi_eq, hak])
      · rintro ⟨i, hi, rfl⟩
        refine ⟨⟨i, by omega, rfl⟩, ?_⟩
        intro heq
        have hlt : a i < a (k' + 1) := ha.strictMono (by omega)
        omega
    have hp_lt : (m + 1) / 2 < m := by omega
    have hdiff : P₁ \ {m} = P₂ \ {m} := ih _ hp_lt _ _ (hparent h₁) (hparent h₂)
    ext x
    by_cases hxm : x = m
    · subst hxm
      exact ⟨fun _ => h₂.max_mem, fun _ => h₁.max_mem⟩
    · have : x ∈ P₁ \ {m} ↔ x ∈ P₂ \ {m} := by rw [hdiff]
      simpa [Set.mem_sdiff, hxm] using this

/-- The set of restrictions `S ∩ [2, 2N]` as `S` ranges over all canonical sets. -/
def canonicalRestrictions (N : ℕ) : Set (Set ℕ) :=
  {P : Set ℕ | ∃ S : Set ℕ, IsCanonicalSet S ∧ S ∩ Set.Icc 2 (2 * N) = P}

/-- The unique canonical prefix `P(m)` with maximum `m` (for `m ≥ 2`, and `∅` otherwise). -/
noncomputable def canonicalPrefixOf (m : ℕ) : Set ℕ :=
  if h : 2 ≤ m then (exists_canonicalPrefix m h).choose else ∅

lemma canonicalPrefixOf_spec {m : ℕ} (hm : 2 ≤ m) :
    IsCanonicalPrefix (canonicalPrefixOf m) m := by
  simp only [canonicalPrefixOf, hm, ↓reduceDIte]
  exact (exists_canonicalPrefix m hm).choose_spec

lemma canonicalPrefixOf_eq {P : Set ℕ} {m : ℕ} (hP : IsCanonicalPrefix P m) :
    P = canonicalPrefixOf m :=
  canonicalPrefix_unique m P (canonicalPrefixOf m) hP
    (canonicalPrefixOf_spec (hP.ge_two_of_mem hP.max_mem))

/-- **Proposition 6.1(b) (explicit bijection)**: for every `N ≥ 1`, the map
`m ↦ canonicalPrefixOf m` is a bijection from `(N, 2N]` onto `canonicalRestrictions N`. -/
theorem canonicalRestrictions_bijOn {N : ℕ} (hN : 1 ≤ N) :
    Set.BijOn canonicalPrefixOf (Set.Ioc N (2 * N)) (canonicalRestrictions N) := by
  have himg : canonicalPrefixOf '' Set.Ioc N (2 * N) = canonicalRestrictions N := by
    ext P
    simp only [canonicalRestrictions, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ioc]
    constructor
    · rintro ⟨m, ⟨hmgt, hmle⟩, rfl⟩
      have hm2 : 2 ≤ m := by omega
      rcases canonicalPrefixOf_spec hm2 with ⟨a, k, ha, hak, hfm⟩
      refine ⟨Set.range a, ⟨a, ∅, ha, Set.empty_subset _, (Set.union_empty _).symm⟩, ?_⟩
      rw [hfm]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Icc, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨i, rfl⟩, _, hx2N⟩
        refine ⟨i, ?_, rfl⟩
        by_contra hgt_k
        have h1 : a (k + 1) ≤ a i := ha.strictMono.monotone (by omega)
        have h2 : 2 * a k - 1 ≤ a (k + 1) := ha.two_mul_sub_one_le k
        omega
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, rfl⟩, ha.ge_two i, le_trans (ha.strictMono.monotone hi) (by omega)⟩
    · rintro ⟨S, hS, rfl⟩
      rw [isCanonicalSet_iff_sdiff] at hS
      rcases hS with ⟨a, ha, hrange⟩
      rcases canonicalSeq_unique_in_dyadic ha hN with ⟨k, ⟨hgt, hle⟩, _⟩
      have hP : IsCanonicalPrefix (S ∩ Set.Icc 2 (2 * N)) (a k) := by
        refine ⟨a, k, ha, rfl, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hxS, hx2, hx2N⟩
          have hxrange : x ∈ Set.range a := by
            rw [← hrange]
            exact ⟨hxS, by simp only [Set.mem_singleton_iff]; omega⟩
          rcases hxrange with ⟨i, rfl⟩
          refine ⟨i, ?_, rfl⟩
          by_contra hgt_k
          have h1 : a (k + 1) ≤ a i := ha.strictMono.monotone (by omega)
          have h2 : 2 * a k - 1 ≤ a (k + 1) := ha.two_mul_sub_one_le k
          omega
        · rintro ⟨i, hi, rfl⟩
          have hmem : a i ∈ S := by
            have : a i ∈ S \ {1} := by rw [hrange]; exact ⟨i, rfl⟩
            exact this.1
          exact ⟨hmem, ha.ge_two i, le_trans (ha.strictMono.monotone hi) hle⟩
      exact ⟨a k, ⟨hgt, hle⟩, (canonicalPrefixOf_eq hP).symm⟩
  have hinj : Set.InjOn canonicalPrefixOf (Set.Ioc N (2 * N)) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 := canonicalPrefixOf_spec (m := m₁) (by have := hm₁.1; omega)
    have h2 := canonicalPrefixOf_spec (m := m₂) (by have := hm₂.1; omega)
    have hle1 : m₁ ≤ m₂ := h2.le_max (heq ▸ h1.max_mem)
    have hle2 : m₂ ≤ m₁ := h1.le_max (heq.symm ▸ h2.max_mem)
    omega
  refine ⟨fun m hm => ?_, hinj, ?_⟩
  · rw [← himg]
    exact Set.mem_image_of_mem canonicalPrefixOf hm
  · rw [← himg]
    exact Set.surjOn_image canonicalPrefixOf _

/-- **Remark 2 / Proposition 6.1(b) (exact count `N`)**: for every `N ≥ 1`, canonical
restrictions to `[2, 2N]` biject with `(N, 2N]`, so there are exactly `N` of them. -/
theorem canonicalRestrictions_ncard {N : ℕ} (hN : 1 ≤ N) :
    (canonicalRestrictions N).ncard = N := by
  have hbij := canonicalRestrictions_bijOn hN
  rw [← hbij.image_eq, hbij.injOn.ncard_image]
  have hcoe : (Set.Ioc N (2 * N) : Set ℕ) = (Finset.Ioc N (2 * N) : Set ℕ) := by
    ext x; simp
  rw [hcoe, Set.ncard_coe_finset, Nat.card_Ioc]
  omega

/-- Equivalent form of Proposition 6.1(b) (bijection) stated directly in terms of
`HasUniqueSumPerm` for `S ⊆ ℤ_{>0}`. -/
theorem goodRestrictions_bijOn {N : ℕ} (hN : 1 ≤ N) :
    Set.BijOn canonicalPrefixOf (Set.Ioc N (2 * N))
      {P : Set ℕ | ∃ S : Set ℕ, (∀ x ∈ S, 0 < x) ∧ HasUniqueSumPerm S ∧
        S ∩ Set.Icc 2 (2 * N) = P} := by
  have heq :
      {P : Set ℕ | ∃ S : Set ℕ, (∀ x ∈ S, 0 < x) ∧ HasUniqueSumPerm S ∧
        S ∩ Set.Icc 2 (2 * N) = P} = canonicalRestrictions N := by
    ext P
    simp only [canonicalRestrictions, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, hpos, hS, rfl⟩
      exact ⟨S, uniqueSumPerm_imp_canonicalSet hpos hS, rfl⟩
    · rintro ⟨S, hS, rfl⟩
      refine ⟨S, ?_, canonicalSet_imp_uniqueSumPerm hS, rfl⟩
      rcases hS with ⟨a, T, ha, hT, rfl⟩
      rintro x (⟨i, rfl⟩ | hxT)
      · have := ha.ge_two i; omega
      · have := hT hxT; simp only [Set.mem_singleton_iff] at this; omega
  rw [heq]
  exact canonicalRestrictions_bijOn hN

/-- Equivalent form of Proposition 6.1(b) (count `N`) stated directly in terms of
`HasUniqueSumPerm` for `S ⊆ ℤ_{>0}`. -/
theorem goodRestrictions_ncard {N : ℕ} (hN : 1 ≤ N) :
    ({P : Set ℕ | ∃ S : Set ℕ, (∀ x ∈ S, 0 < x) ∧ HasUniqueSumPerm S ∧
      S ∩ Set.Icc 2 (2 * N) = P}).ncard = N := by
  have hbij := goodRestrictions_bijOn hN
  rw [← hbij.image_eq, hbij.injOn.ncard_image]
  have hcoe : (Set.Ioc N (2 * N) : Set ℕ) = (Finset.Ioc N (2 * N) : Set ℕ) := by
    ext x; simp
  rw [hcoe, Set.ncard_coe_finset, Nat.card_Ioc]
  omega

end SumPerm
