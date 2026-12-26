import SumPerm.Interval

namespace SumPerm

/-- Paste a permutation `π'` on the lower block `[1, a - n - 1]` with the reflection
`i ↦ a - i` on the upper block `[a - n, n]` (in 0-indexed `Fin n` coordinates:
`i.val < a - n - 1` uses `π'`, and `i.val ≥ a - n - 1` maps to `a - 2 - i.val`). -/
def pasteReflection (n a : ℕ) (h1 : n < a) (h2 : a ≤ 2 * n)
    (π' : Equiv.Perm (Fin (a - n - 1))) : Equiv.Perm (Fin n) where
  toFun i :=
    if h : i.val < a - n - 1 then
      ⟨(π' ⟨i.val, h⟩).val, by have := (π' ⟨i.val, h⟩).isLt; omega⟩
    else
      ⟨a - 2 - i.val, by omega⟩
  invFun i :=
    if h : i.val < a - n - 1 then
      ⟨(π'⁻¹ ⟨i.val, h⟩).val, by have := (π'⁻¹ ⟨i.val, h⟩).isLt; omega⟩
    else
      ⟨a - 2 - i.val, by omega⟩
  left_inv i := by
    by_cases h : i.val < a - n - 1
    · simp only [h, ↓reduceDIte]
      have hlt : (π' ⟨i.val, h⟩).val < a - n - 1 := (π' ⟨i.val, h⟩).isLt
      simp only [hlt, ↓reduceDIte]
      apply Fin.ext
      change (π'.symm (π' ⟨i.val, h⟩)).val = i.val
      simp
    · simp only [h, ↓reduceDIte]
      have hge : ¬ (a - 2 - i.val < a - n - 1) := by omega
      simp only [hge, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      omega
  right_inv i := by
    by_cases h : i.val < a - n - 1
    · simp only [h, ↓reduceDIte]
      have hlt : (π'⁻¹ ⟨i.val, h⟩).val < a - n - 1 := (π'⁻¹ ⟨i.val, h⟩).isLt
      simp only [hlt, ↓reduceDIte]
      apply Fin.ext
      change (π' (π'.symm ⟨i.val, h⟩)).val = i.val
      simp
    · simp only [h, ↓reduceDIte]
      have hge : ¬ (a - 2 - i.val < a - n - 1) := by omega
      simp only [hge, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      omega

lemma pasteReflection_val_lt {n a : ℕ} (h1 : n < a) (h2 : a ≤ 2 * n)
    (π' : Equiv.Perm (Fin (a - n - 1))) {i : Fin n} (hi : i.val < a - n - 1) :
    (pasteReflection n a h1 h2 π' i).val = (π' ⟨i.val, hi⟩).val := by
  simp [pasteReflection, hi]

lemma pasteReflection_val_ge {n a : ℕ} (h1 : n < a) (h2 : a ≤ 2 * n)
    (π' : Equiv.Perm (Fin (a - n - 1))) {i : Fin n} (hi : a - n - 1 ≤ i.val) :
    (pasteReflection n a h1 h2 π' i).val = a - 2 - i.val := by
  have hnot : ¬ (i.val < a - n - 1) := by omega
  simp [pasteReflection, hnot]

lemma pasteReflection_isSumPerm {P : Set ℕ} {n a : ℕ}
    (h1 : n < a) (h2 : a ≤ 2 * n) (haP : a ∈ P)
    {π' : Equiv.Perm (Fin (a - n - 1))} (hπ' : IsSumPerm P π') :
    IsSumPerm P (pasteReflection n a h1 h2 π') := by
  intro i
  by_cases hi : i.val < a - n - 1
  · rw [pasteReflection_val_lt h1 h2 π' hi]
    exact hπ' ⟨i.val, hi⟩
  · rw [pasteReflection_val_ge h1 h2 π' (by omega)]
    have hsum : (i.val + 1) + (a - 2 - i.val + 1) = a := by omega
    rw [hsum]
    exact haP

/-- Key forcing step of Lemma 2: any sum-permutation for a canonical prefix `P` with
maximum `a ∈ (n, 2n]` must act as `i ↦ a - i` on `[a - n, n]`. -/
lemma reflection_forced_on_upper {P : Set ℕ} {a n : ℕ}
    (hn : 2 ≤ n) (hP : IsCanonicalPrefix P a) (hgt : n < a) (hle : a ≤ 2 * n)
    {π : Equiv.Perm (Fin n)} (hπ : IsSumPerm P π) :
    ∀ i : Fin n, a - n - 1 ≤ i.val → (π i).val = a - 2 - i.val := by
  rcases hP with ⟨seq, k, hseq, hseq_k, rfl⟩
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    rw [hseq.1] at hseq_k
    omega
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set b := seq k'
  have hb_ge2 : 2 ≤ b := hseq.ge_two k'
  have ha_step : a = 2 * b - 1 ∨ a = 2 * b := by
    rw [← hseq_k]
    exact hseq.2 k'
  have hb_le_n : b ≤ n := by rcases ha_step with h | h <;> omega
  -- Any element of P strictly greater than b must equal a.
  have hP_gt_b : ∀ x ∈ ({x | ∃ i ≤ k' + 1, seq i = x} : Set ℕ), b < x → x = a := by
    rintro x ⟨i, hi, rfl⟩ hlt
    have hik : k' < i := by
      by_contra hle'
      have : seq i ≤ seq k' := hseq.strictMono.monotone (by omega)
      omega
    have hi_eq : i = k' + 1 := by omega
    rw [hi_eq, hseq_k]
  -- Step 1: rows with i.val + 1 ≥ b are forced to a - (i.val + 1).
  have hstep1 : ∀ i : Fin n, b ≤ i.val + 1 → (π i).val = a - 2 - i.val := by
    intro i hi
    have hmem := hπ i
    have hsum : (i.val + 1) + ((π i).val + 1) = a := hP_gt_b _ hmem (by omega)
    omega
  -- Step 2: columns with v.val + 1 ≥ b + 1 are forced to come from a - (v.val + 1).
  have hstep2_inv : ∀ v : Fin n, b + 1 ≤ v.val + 1 → (π⁻¹ v).val = a - 2 - v.val := by
    intro v hv
    have hmem := isSumPerm_symm hπ v
    have hsum : (v.val + 1) + ((π⁻¹ v).val + 1) = a := hP_gt_b _ hmem (by omega)
    omega
  have hstep2 : ∀ i : Fin n, a - n - 1 ≤ i.val → i.val + 1 ≤ a - (b + 1) →
      (π i).val = a - 2 - i.val := by
    intro i hi1 hi2
    let v : Fin n := ⟨a - 2 - i.val, by omega⟩
    have hv : b + 1 ≤ v.val + 1 := by dsimp [v]; omega
    have hinv : (π⁻¹ v).val = i.val := by
      have := hstep2_inv v hv
      dsimp [v] at this ⊢
      omega
    have hinv_eq : π⁻¹ v = i := Fin.ext hinv
    have hpi : π i = v := by
      rw [← hinv_eq]
      exact Equiv.apply_symm_apply π v
    rw [hpi]
  -- Step 3: combine according to a = 2b or a = 2b - 1.
  intro i hi
  rcases ha_step with ha_odd | ha_even
  · -- a = 2b - 1: Step 1 covers i+1 ≥ b, Step 2 covers i+1 ≤ b-2, remaining is i+1 = b-1.
    by_cases h1 : b ≤ i.val + 1
    · exact hstep1 i h1
    · by_cases h2 : i.val + 1 ≤ b - 2
      · exact hstep2 i hi (by omega)
      · have hi_eq : i.val + 1 = b - 1 := by omega
        let vb : Fin n := ⟨b - 1, by omega⟩
        have hmem := isSumPerm_symm hπ vb
        have hsum : (vb.val + 1) + ((π⁻¹ vb).val + 1) = a := hP_gt_b _ hmem (by dsimp [vb]; omega)
        have hinv_eq : π⁻¹ vb = i := by
          apply Fin.ext
          dsimp only [vb] at hsum ⊢
          omega
        have hpi : π i = vb := by
          rw [← hinv_eq]
          exact Equiv.apply_symm_apply π vb
        rw [hpi]
        dsimp [vb]
        omega
  · -- a = 2b: Step 1 covers i+1 ≥ b, Step 2 covers i+1 ≤ b-1.
    by_cases h1 : b ≤ i.val + 1
    · exact hstep1 i h1
    · exact hstep2 i hi (by omega)

/-- Lemma 2 (Reflection Lemma): if `S ∩ [2, 2n] = P` where `P` is a canonical prefix
with maximum `a ∈ (n, 2n]`, then `S` admits a unique sum-permutation of `[n]`. -/
theorem reflection_unique :
    ∀ n : ℕ, 1 ≤ n → ∀ {S P : Set ℕ} {a : ℕ},
      IsCanonicalPrefix P a → n < a → a ≤ 2 * n →
      S ∩ Set.Icc 2 (2 * n) = P →
      ∃! π : Equiv.Perm (Fin n), IsSumPerm S π := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih hn S P a hP hgt hle hSP
  have hP_sub : P ∩ Set.Icc 2 (2 * n) = P := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, and_iff_left_iff_imp]
    intro hx
    exact ⟨hP.ge_two_of_mem hx, le_trans (hP.le_max hx) hle⟩
  have hcongr : ∀ π : Equiv.Perm (Fin n), IsSumPerm S π ↔ IsSumPerm P π :=
    fun π => isSumPerm_congr (by rw [hSP, hP_sub])
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨Equiv.refl (Fin 1), ?_, ?_⟩
    · dsimp only
      rw [hcongr]
      intro i
      have hi : i.val = 0 := by omega
      simp only [Equiv.refl_apply, hi]
      exact hP.two_mem
    · intro π _
      ext i
      omega
  · have hn2 : 2 ≤ n := by omega
    set n' := a - n - 1 with hn'_def
    -- Obtain the unique lower-block permutation π' on Fin n'.
    have hex_lo : ∃! π' : Equiv.Perm (Fin n'), IsSumPerm P π' := by
      by_cases hn'0 : n' = 0
      · refine ⟨Equiv.refl (Fin n'), ?_, ?_⟩
        · intro i; exact absurd i.isLt (by omega)
        · intro π' _; ext i; exact absurd i.isLt (by omega)
      · have hn'1 : 1 ≤ n' := by omega
        have hn'_lt_n : n' < n := by omega
        have hn'_lt_a : n' < a := by omega
        obtain ⟨m', hm'gt, hm'le, hP'⟩ := canonicalPrefix_inter_le hP hn'1 hn'_lt_a
        exact ih n' hn'_lt_n hn'1 hP' hm'gt hm'le rfl
    rcases hex_lo with ⟨π', hπ', hπ'_uniq⟩
    refine ⟨pasteReflection n a hgt hle π', ?_, ?_⟩
    · dsimp only
      rw [hcongr]
      exact pasteReflection_isSumPerm hgt hle hP.max_mem hπ'
    · intro π hπS
      have hπ : IsSumPerm P π := (hcongr π).mp hπS
      have hupper : ∀ i : Fin n, n' ≤ i.val → (π i).val = a - 2 - i.val :=
        reflection_forced_on_upper hn2 hP hgt hle hπ
      have hupper_inv : ∀ i : Fin n, n' ≤ i.val → (π⁻¹ i).val = a - 2 - i.val :=
        reflection_forced_on_upper hn2 hP hgt hle (isSumPerm_symm hπ)
      -- Therefore π and π⁻¹ both preserve the lower block `val < n'`.
      have hlo : ∀ i : Fin n, i.val < n' → (π i).val < n' := by
        intro i hi
        by_contra hge
        have hge' : n' ≤ (π i).val := by omega
        let j : Fin n := ⟨a - 2 - (π i).val, by omega⟩
        have hj_ge : n' ≤ j.val := by dsimp [j]; omega
        have hpj : (π j).val = (π i).val := by
          rw [hupper j hj_ge]
          dsimp [j]
          omega
        have hji : j = i := π.injective (Fin.ext hpj)
        have : j.val = i.val := congrArg Fin.val hji
        omega
      have hlo_inv : ∀ i : Fin n, i.val < n' → (π⁻¹ i).val < n' := by
        intro i hi
        by_contra hge
        have hge' : n' ≤ (π⁻¹ i).val := by omega
        let j : Fin n := ⟨a - 2 - (π⁻¹ i).val, by omega⟩
        have hj_ge : n' ≤ j.val := by dsimp [j]; omega
        have hpj : (π⁻¹ j).val = (π⁻¹ i).val := by
          rw [hupper_inv j hj_ge]
          dsimp [j]
          omega
        have hji : j = i := π⁻¹.injective (Fin.ext hpj)
        have : j.val = i.val := congrArg Fin.val hji
        omega
      -- Restrict π to Fin n'.
      let π_lo : Equiv.Perm (Fin n') :=
        { toFun := fun i => ⟨(π ⟨i.val, by omega⟩).val, hlo ⟨i.val, by omega⟩ i.isLt⟩
          invFun := fun i => ⟨(π⁻¹ ⟨i.val, by omega⟩).val, hlo_inv ⟨i.val, by omega⟩ i.isLt⟩
          left_inv := fun i => by
            apply Fin.ext
            dsimp only
            change (π.symm (π ⟨i.val, by omega⟩)).val = i.val
            simp
          right_inv := fun i => by
            apply Fin.ext
            dsimp only
            change (π (π.symm ⟨i.val, by omega⟩)).val = i.val
            simp }
      have hπ_lo : IsSumPerm P π_lo := fun i => hπ ⟨i.val, by omega⟩
      have hπ_lo_eq : π_lo = π' := hπ'_uniq π_lo hπ_lo
      -- Reconstruct π = pasteReflection π'.
      ext i
      by_cases hi : i.val < n'
      · rw [pasteReflection_val_lt hgt hle π' hi, ← hπ_lo_eq]
        rfl
      · rw [pasteReflection_val_ge hgt hle π' (by omega)]
        exact hupper i (by omega)

/-- Convenience corollary of Lemma 2: for `n ≥ 2`, the unique permutation satisfies
`π(n) = a - n` (in 0-indexed coordinates, `(π ⟨n - 1, _⟩).val = a - n - 1`). -/
lemma reflection_last_val {S P : Set ℕ} {a n : ℕ}
    (hn : 2 ≤ n) (hP : IsCanonicalPrefix P a) (hgt : n < a) (hle : a ≤ 2 * n)
    (hSP : S ∩ Set.Icc 2 (2 * n) = P)
    {π : Equiv.Perm (Fin n)} (hπ : IsSumPerm S π) :
    (π ⟨n - 1, by omega⟩).val = a - n - 1 := by
  have hP_sub : P ∩ Set.Icc 2 (2 * n) = P := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, and_iff_left_iff_imp]
    intro hx
    exact ⟨hP.ge_two_of_mem hx, le_trans (hP.le_max hx) hle⟩
  have hπP : IsSumPerm P π := (isSumPerm_congr (by rw [hSP, hP_sub])).mp hπ
  have h := reflection_forced_on_upper hn hP hgt hle hπP ⟨n - 1, by omega⟩ (by dsimp only; omega)
  dsimp only at h
  omega

/-- Theorem 2 (Sufficiency, (iii) ⇒ (i)): every canonical set admits a unique
sum-permutation for every `n ≥ 1`, and it is an involution. -/
theorem canonicalSet_imp_uniqueSumPerm {S : Set ℕ} (hS : IsCanonicalSet S) :
    HasUniqueSumPerm S := by
  rw [isCanonicalSet_iff_sdiff] at hS
  rcases hS with ⟨a, ha, hrange⟩
  intro n hn
  rcases canonicalSeq_unique_in_dyadic ha hn with ⟨k, ⟨hgt, hle⟩, _⟩
  let P : Set ℕ := {x | ∃ i ≤ k, a i = x}
  have hP : IsCanonicalPrefix P (a k) := ⟨a, k, ha, rfl, rfl⟩
  have hSP : S ∩ Set.Icc 2 (2 * n) = P := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, P, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxS, hx2, hx2n⟩
      have hxne1 : x ≠ 1 := by omega
      have hxrange : x ∈ Set.range a := by rw [← hrange]; exact ⟨hxS, hxne1⟩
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
  exact reflection_unique n hn hP hgt hle hSP

/-- Any unique sum-permutation is automatically an involution (`π⁻¹ = π`). -/
theorem uniqueSumPerm_involution {S : Set ℕ} {n : ℕ} {π : Equiv.Perm (Fin n)}
    (huniq : ∃! σ : Equiv.Perm (Fin n), IsSumPerm S σ) (hπ : IsSumPerm S π) :
    π⁻¹ = π := by
  rcases huniq with ⟨σ, _, hσ⟩
  have h1 : π = σ := hσ π hπ
  have h2 : π⁻¹ = σ := hσ π⁻¹ (isSumPerm_symm hπ)
  rw [h2, ← h1]

/-- Lemma 3.1 ("Moreover" clause): if `S ∩ [2, 2n] = P` is a canonical prefix with
maximum `a ∈ (n, 2n]`, then the unique sum-permutation `π` on `Fin n` acts as `i ↦ a - i`
on `[a - n, n]` and restricts to the sum-permutation `π'` for `P` on `[1, a - n - 1]`. -/
theorem reflection_structure {S P : Set ℕ} {a n : ℕ}
    (hn : 1 ≤ n) (hP : IsCanonicalPrefix P a) (hgt : n < a) (hle : a ≤ 2 * n)
    (hSP : S ∩ Set.Icc 2 (2 * n) = P)
    {π : Equiv.Perm (Fin n)} (hπ : IsSumPerm S π)
    {π' : Equiv.Perm (Fin (a - n - 1))} (hπ' : IsSumPerm P π') :
    (∀ i : Fin n, a - n - 1 ≤ i.val → (π i).val = a - 2 - i.val) ∧
    (∀ i : Fin n, (hi : i.val < a - n - 1) → (π i).val = (π' ⟨i.val, hi⟩).val) := by
  have hP_sub : P ∩ Set.Icc 2 (2 * n) = P := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, and_iff_left_iff_imp]
    intro hx
    exact ⟨hP.ge_two_of_mem hx, le_trans (hP.le_max hx) hle⟩
  have hpaste_P : IsSumPerm P (pasteReflection n a hgt hle π') :=
    pasteReflection_isSumPerm hgt hle hP.max_mem hπ'
  have hpaste_S : IsSumPerm S (pasteReflection n a hgt hle π') :=
    (isSumPerm_congr (by rw [hSP, hP_sub])).mpr hpaste_P
  rcases reflection_unique n hn hP hgt hle hSP with ⟨σ, _, hσ⟩
  have hpi_eq : π = pasteReflection n a hgt hle π' :=
    (hσ π hπ).trans (hσ _ hpaste_S).symm
  rw [hpi_eq]
  exact ⟨fun i hi => pasteReflection_val_ge hgt hle π' hi,
    fun i hi => pasteReflection_val_lt hgt hle π' hi⟩

/-- Theorem 3.2 (Explicit reflection recursion (3.1)): for a canonical set `S`, `n ≥ 1`,
and the unique `a ∈ S ∩ (n, 2n]`, the unique sum-permutation `π` on `Fin n` acts as
`i ↦ a - i` on `[a - n, n]` and agrees with the unique sum-permutation `π'` on
`[1, a - n - 1]`. -/
theorem canonicalSet_reflection_recursion {S : Set ℕ} (hS : IsCanonicalSet S)
    {n a : ℕ} (hn : 1 ≤ n) (haS : a ∈ S) (hgt : n < a) (hle : a ≤ 2 * n)
    {π : Equiv.Perm (Fin n)} (hπ : IsSumPerm S π)
    {π' : Equiv.Perm (Fin (a - n - 1))} (hπ' : IsSumPerm S π') :
    (∀ i : Fin n, a - n - 1 ≤ i.val → (π i).val = a - 2 - i.val) ∧
    (∀ i : Fin n, (hi : i.val < a - n - 1) → (π i).val = (π' ⟨i.val, hi⟩).val) := by
  have hpaste : IsSumPerm S (pasteReflection n a hgt hle π') :=
    pasteReflection_isSumPerm hgt hle haS hπ'
  rcases canonicalSet_imp_uniqueSumPerm hS n hn with ⟨σ, _, hσ⟩
  have hpi_eq : π = pasteReflection n a hgt hle π' :=
    (hσ π hπ).trans (hσ _ hpaste).symm
  rw [hpi_eq]
  exact ⟨fun i hi => pasteReflection_val_ge hgt hle π' hi,
    fun i hi => pasteReflection_val_lt hgt hle π' hi⟩

end SumPerm
