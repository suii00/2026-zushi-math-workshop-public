import SumPerm.Reflection

namespace SumPerm

/-- Extend a permutation of `Fin (n - 1)` to `Fin n` by fixing the last element `n - 1`. -/
def extendFix {n : ℕ} (hn : 1 ≤ n) (π' : Equiv.Perm (Fin (n - 1))) : Equiv.Perm (Fin n) where
  toFun i :=
    if h : i.val < n - 1 then
      ⟨(π' ⟨i.val, h⟩).val, by have := (π' ⟨i.val, h⟩).isLt; omega⟩
    else
      ⟨n - 1, by omega⟩
  invFun i :=
    if h : i.val < n - 1 then
      ⟨(π'⁻¹ ⟨i.val, h⟩).val, by have := (π'⁻¹ ⟨i.val, h⟩).isLt; omega⟩
    else
      ⟨n - 1, by omega⟩
  left_inv i := by
    by_cases h : i.val < n - 1
    · simp only [h, ↓reduceDIte]
      have hlt : (π' ⟨i.val, h⟩).val < n - 1 := (π' ⟨i.val, h⟩).isLt
      simp only [hlt, ↓reduceDIte]
      apply Fin.ext
      change (π'.symm (π' ⟨i.val, h⟩)).val = i.val
      simp
    · simp only [h, ↓reduceDIte]
      have hge : ¬ (n - 1 < n - 1) := by omega
      simp only [hge, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      omega
  right_inv i := by
    by_cases h : i.val < n - 1
    · simp only [h, ↓reduceDIte]
      have hlt : (π'⁻¹ ⟨i.val, h⟩).val < n - 1 := (π'⁻¹ ⟨i.val, h⟩).isLt
      simp only [hlt, ↓reduceDIte]
      apply Fin.ext
      change (π' (π'.symm ⟨i.val, h⟩)).val = i.val
      simp
    · simp only [h, ↓reduceDIte]
      have hge : ¬ (n - 1 < n - 1) := by omega
      simp only [hge, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      omega

lemma extendFix_last {n : ℕ} (hn : 1 ≤ n) (π' : Equiv.Perm (Fin (n - 1))) :
    (extendFix hn π' ⟨n - 1, by omega⟩).val = n - 1 := by
  simp [extendFix]

lemma extendFix_isSumPerm {P S : Set ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hPS : P ⊆ S) (h2n : 2 * n ∈ S)
    {π' : Equiv.Perm (Fin (n - 1))} (hπ' : IsSumPerm P π') :
    IsSumPerm S (extendFix hn π') := by
  intro i
  by_cases h : i.val < n - 1
  · simp only [extendFix, Equiv.coe_fn_mk, h, ↓reduceDIte]
    exact hPS (hπ' ⟨i.val, h⟩)
  · simp only [extendFix, Equiv.coe_fn_mk, h, ↓reduceDIte]
    have hsum : (i.val + 1) + ((n - 1) + 1) = 2 * n := by omega
    rw [hsum]
    exact h2n

/-- Extend a permutation of `Fin (n - 2)` to `Fin n` by swapping `n - 2` and `n - 1`. -/
def extendSwap {n : ℕ} (hn : 2 ≤ n) (π' : Equiv.Perm (Fin (n - 2))) : Equiv.Perm (Fin n) where
  toFun i :=
    if h : i.val < n - 2 then
      ⟨(π' ⟨i.val, h⟩).val, by have := (π' ⟨i.val, h⟩).isLt; omega⟩
    else if i.val = n - 2 then
      ⟨n - 1, by omega⟩
    else
      ⟨n - 2, by omega⟩
  invFun i :=
    if h : i.val < n - 2 then
      ⟨(π'⁻¹ ⟨i.val, h⟩).val, by have := (π'⁻¹ ⟨i.val, h⟩).isLt; omega⟩
    else if i.val = n - 2 then
      ⟨n - 1, by omega⟩
    else
      ⟨n - 2, by omega⟩
  left_inv i := by
    by_cases h : i.val < n - 2
    · simp only [h, ↓reduceDIte]
      have hlt : (π' ⟨i.val, h⟩).val < n - 2 := (π' ⟨i.val, h⟩).isLt
      simp only [hlt, ↓reduceDIte]
      apply Fin.ext
      change (π'.symm (π' ⟨i.val, h⟩)).val = i.val
      simp
    · simp only [h, ↓reduceDIte]
      by_cases h2 : i.val = n - 2
      · simp only [h2, ↓reduceIte]
        have hnot1 : ¬ (n - 1 < n - 2) := by omega
        have hnot2 : ¬ (n - 1 = n - 2) := by omega
        simp only [hnot1, ↓reduceDIte, hnot2, ↓reduceIte]
        apply Fin.ext
        dsimp only
        omega
      · simp only [h2, ↓reduceIte]
        have hnot1 : ¬ (n - 2 < n - 2) := by omega
        simp only [hnot1, ↓reduceDIte]
        apply Fin.ext
        dsimp only
        omega
  right_inv i := by
    by_cases h : i.val < n - 2
    · simp only [h, ↓reduceDIte]
      have hlt : (π'⁻¹ ⟨i.val, h⟩).val < n - 2 := (π'⁻¹ ⟨i.val, h⟩).isLt
      simp only [hlt, ↓reduceDIte]
      apply Fin.ext
      change (π' (π'.symm ⟨i.val, h⟩)).val = i.val
      simp
    · simp only [h, ↓reduceDIte]
      by_cases h2 : i.val = n - 2
      · simp only [h2, ↓reduceIte]
        have hnot1 : ¬ (n - 1 < n - 2) := by omega
        have hnot2 : ¬ (n - 1 = n - 2) := by omega
        simp only [hnot1, ↓reduceDIte, hnot2, ↓reduceIte]
        apply Fin.ext
        dsimp only
        omega
      · simp only [h2, ↓reduceIte]
        have hnot1 : ¬ (n - 2 < n - 2) := by omega
        simp only [hnot1, ↓reduceDIte]
        apply Fin.ext
        dsimp only
        omega

lemma extendSwap_last {n : ℕ} (hn : 2 ≤ n) (π' : Equiv.Perm (Fin (n - 2))) :
    (extendSwap hn π' ⟨n - 1, by omega⟩).val = n - 2 := by
  have h1 : ¬ (n - 1 < n - 2) := by omega
  have h2 : ¬ (n - 1 = n - 2) := by omega
  simp [extendSwap, h1, h2]

lemma extendSwap_isSumPerm {P S : Set ℕ} {n : ℕ} (hn : 2 ≤ n)
    (hPS : P ⊆ S) (h2n1 : 2 * n - 1 ∈ S)
    {π' : Equiv.Perm (Fin (n - 2))} (hπ' : IsSumPerm P π') :
    IsSumPerm S (extendSwap hn π') := by
  intro i
  by_cases h : i.val < n - 2
  · simp only [extendSwap, Equiv.coe_fn_mk, h, ↓reduceDIte]
    exact hPS (hπ' ⟨i.val, h⟩)
  · simp only [extendSwap, Equiv.coe_fn_mk, h, ↓reduceDIte]
    by_cases h2 : i.val = n - 2
    · simp only [h2, ↓reduceIte]
      have hsum : n - 2 + 1 + (n - 1 + 1) = 2 * n - 1 := by omega
      rw [hsum]
      exact h2n1
    · simp only [h2, ↓reduceIte]
      have hsum : (i.val + 1) + ((n - 2) + 1) = 2 * n - 1 := by omega
      rw [hsum]
      exact h2n1

/-- Lemma 3 (Two-Matching Lemma): adding any nonempty `E ⊆ {2n - 1, 2n} \ P` to a
canonical prefix `P` with maximum `a ∈ (n, 2n]` yields at least two distinct sum-permutations. -/
theorem two_matchings_of_extra {P E : Set ℕ} {a n : ℕ}
    (hn : 2 ≤ n) (hP : IsCanonicalPrefix P a) (hgt : n < a) (hle : a ≤ 2 * n)
    (hE_sub : E ⊆ {2 * n - 1, 2 * n}) (hE_disj : ∀ x ∈ E, x ∉ P) (hE_ne : E.Nonempty) :
    ∃ π₁ π₂ : Equiv.Perm (Fin n), IsSumPerm (P ∪ E) π₁ ∧ IsSumPerm (P ∪ E) π₂ ∧ π₁ ≠ π₂ := by
  have hP_inter : P ∩ Set.Icc 2 (2 * n) = P := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, and_iff_left_iff_imp]
    intro hx
    exact ⟨hP.ge_two_of_mem hx, le_trans (hP.le_max hx) hle⟩
  rcases reflection_unique n (by omega) hP hgt hle hP_inter with ⟨π₁, hπ₁P, _⟩
  have hπ₁ : IsSumPerm (P ∪ E) π₁ := fun i => Or.inl (hπ₁P i)
  have hπ₁_last : (π₁ ⟨n - 1, by omega⟩).val = a - n - 1 :=
    reflection_last_val hn hP hgt hle hP_inter hπ₁P
  by_cases h2n : 2 * n ∈ E
  · -- Case 1: 2n ∈ E. Construct π₂ = extendFix π' where π' solves Fin (n - 1) on P ∩ [2, 2(n-1)].
    obtain ⟨m', hm'gt, hm'le, hP'⟩ := canonicalPrefix_inter_le hP (n' := n - 1) (by omega) (by omega)
    rcases reflection_unique (n - 1) (by omega) hP' hm'gt hm'le rfl with ⟨π', hπ'P, _⟩
    let π₂ := extendFix (by omega : 1 ≤ n) π'
    have hπ₂ : IsSumPerm (P ∪ E) π₂ :=
      extendFix_isSumPerm (by omega) Set.subset_union_left (Or.inr h2n) hπ'P
    refine ⟨π₁, π₂, hπ₁, hπ₂, ?_⟩
    intro heq
    have hval := congrArg (fun f : Equiv.Perm (Fin n) => (f ⟨n - 1, by omega⟩).val) heq
    rw [hπ₁_last, extendFix_last] at hval
    have ha_eq : a = 2 * n := by omega
    rw [ha_eq] at hP
    exact hE_disj (2 * n) h2n hP.max_mem
  · -- Case 2: 2n ∉ E, so 2n - 1 ∈ E.
    have h2n1 : 2 * n - 1 ∈ E := by
      rcases hE_ne with ⟨e, he⟩
      rcases hE_sub he with rfl | rfl
      · exact he
      · exact absurd he h2n
    have hex_prev : ∃ π' : Equiv.Perm (Fin (n - 2)), IsSumPerm P π' := by
      by_cases hn2 : n = 2
      · refine ⟨Equiv.refl (Fin (n - 2)), ?_⟩
        intro i; exact absurd i.isLt (by omega)
      · obtain ⟨m'', hm''gt, hm''le, hP''⟩ :=
          canonicalPrefix_inter_le hP (n' := n - 2) (by omega) (by omega)
        rcases reflection_unique (n - 2) (by omega) hP'' hm''gt hm''le rfl with ⟨π', hπ'P, _⟩
        exact ⟨π', hπ'P⟩
    rcases hex_prev with ⟨π', hπ'P⟩
    let π₂ := extendSwap hn π'
    have hπ₂ : IsSumPerm (P ∪ E) π₂ :=
      extendSwap_isSumPerm hn Set.subset_union_left (Or.inr h2n1) hπ'P
    refine ⟨π₁, π₂, hπ₁, hπ₂, ?_⟩
    intro heq
    have hval := congrArg (fun f : Equiv.Perm (Fin n) => (f ⟨n - 1, by omega⟩).val) heq
    rw [hπ₁_last, extendSwap_last] at hval
    have ha_eq : a = 2 * n - 1 := by omega
    rw [ha_eq] at hP
    exact hE_disj (2 * n - 1) h2n1 hP.max_mem

/-- Inductive core of Theorem 4: if `S` has a unique sum-permutation for every `n ≥ 1`,
then `S ∩ [2, 2n]` is a canonical prefix with maximum in `(n, 2n]`. -/
lemma uniqueSumPerm_prefix {S : Set ℕ} (hS : HasUniqueSumPerm S) :
    ∀ n ≥ 1, ∃ a, n < a ∧ a ≤ 2 * n ∧ IsCanonicalPrefix (S ∩ Set.Icc 2 (2 * n)) a := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rcases hS 1 le_rfl with ⟨π, hπ, _⟩
    have h2S : 2 ∈ S := by
      have h0 := hπ ⟨0, by omega⟩
      have hv : (π ⟨0, by omega⟩).val = 0 := by omega
      rw [hv] at h0
      exact h0
    have hset : S ∩ Set.Icc 2 (2 * 1) = {2} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, h1, h2⟩; omega
      · rintro rfl; exact ⟨h2S, by omega, by omega⟩
    rw [hset]
    exact ⟨2, by omega, by omega, IsCanonicalPrefix.singleton_two⟩
  | succ k hk ih =>
    rcases ih with ⟨a', ha'gt, ha'le, hP'⟩
    set P := S ∩ Set.Icc 2 (2 * k) with hP_def
    set m := k + 1 with hm_def
    have hsplit : S ∩ Set.Icc 2 (2 * m) = P ∪ (S ∩ {2 * m - 1, 2 * m}) := by
      ext x
      simp only [P, Set.mem_inter_iff, Set.mem_Icc, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxS, h2, h2m⟩
        by_cases hle : x ≤ 2 * k
        · exact Or.inl ⟨hxS, h2, hle⟩
        · exact Or.inr ⟨hxS, by omega⟩
      · rintro (⟨hxS, h2, h2k⟩ | ⟨hxS, rfl | rfl⟩)
        · exact ⟨hxS, h2, by omega⟩
        · exact ⟨hxS, by omega, by omega⟩
        · exact ⟨hxS, by omega, by omega⟩
    by_cases hcase : m < a'
    · -- Case 1: a' > m. Put P_m = P and E = S ∩ {2m - 1, 2m}.
      set E := S ∩ {2 * m - 1, 2 * m}
      have hE_disj : ∀ x ∈ E, x ∉ P := by
        intro x hx hxP
        have h1 : x ≤ 2 * k := hxP.2.2
        have h2 : x = 2 * m - 1 ∨ x = 2 * m := hx.2
        omega
      have hE_empty : E = ∅ := by
        by_contra hne
        have hE_ne : E.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
        obtain ⟨π₁, π₂, h1, h2, hdiff⟩ :=
          two_matchings_of_extra (n := m) (by omega) hP' hcase (by omega)
            Set.inter_subset_right hE_disj hE_ne
        have hPE_inter : (P ∪ E) ∩ Set.Icc 2 (2 * m) = P ∪ E := by
          rw [← hsplit]
          ext x; simp
        have hcongr : ∀ π : Equiv.Perm (Fin m), IsSumPerm S π ↔ IsSumPerm (P ∪ E) π :=
          fun π => isSumPerm_congr (by rw [hsplit, hPE_inter])
        rcases hS m (by omega) with ⟨σ, _, hσ⟩
        exact hdiff ((hσ π₁ ((hcongr π₁).mpr h1)).trans (hσ π₂ ((hcongr π₂).mpr h2)).symm)
      rw [hsplit, hE_empty, Set.union_empty]
      exact ⟨a', hcase, by omega, hP'⟩
    · -- Case 2: a' ≤ m, hence a' = m.
      have ha'_eq : a' = m := by omega
      -- First show S ∩ {2m - 1, 2m} is nonempty using existence of a matching at m.
      have hne_top : (S ∩ {2 * m - 1, 2 * m}).Nonempty := by
        rcases hS m (by omega) with ⟨π, hπ, _⟩
        let s := ((⟨m - 1, by omega⟩ : Fin m).val + 1) + ((π ⟨m - 1, by omega⟩).val + 1)
        have hsS : s ∈ S := hπ ⟨m - 1, by omega⟩
        have hs_gt : m < s := by dsimp [s]; omega
        have hs_le : s ≤ 2 * m := by dsimp [s]; omega
        have hs_not_P : s ∉ P := fun hsP => by
          have := hP'.le_max hsP
          omega
        refine ⟨s, hsS, ?_⟩
        by_contra hnot
        have hs_le_2k : s ≤ 2 * k := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnot
          omega
        exact hs_not_P ⟨hsS, by omega, hs_le_2k⟩
      rcases hne_top with ⟨a, haS, ha_top⟩
      have ha_step : a = 2 * a' - 1 ∨ a = 2 * a' := by
        rw [ha'_eq]
        exact ha_top
      have hPm : IsCanonicalPrefix (insert a P) a := hP'.insert_next ha_step
      set E := (S ∩ {2 * m - 1, 2 * m}) \ {a}
      have hsplit2 : S ∩ Set.Icc 2 (2 * m) = insert a P ∪ E := by
        rw [hsplit]
        ext x
        simp only [E, Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro (hxP | hxTop)
          · exact Or.inl (Or.inr hxP)
          · by_cases hxa : x = a
            · exact Or.inl (Or.inl hxa)
            · exact Or.inr ⟨hxTop, hxa⟩
        · rintro ((rfl | hxP) | ⟨hxTop, _⟩)
          · exact Or.inr ⟨haS, ha_top⟩
          · exact Or.inl hxP
          · exact Or.inr hxTop
      have hE_sub : E ⊆ {2 * m - 1, 2 * m} := fun x hx => hx.1.2
      have hE_disj : ∀ x ∈ E, x ∉ insert a P := by
        intro x hx hxins
        rcases hxins with rfl | hxP
        · exact hx.2 rfl
        · have h1 : x ≤ 2 * k := hxP.2.2
          have h2 : x = 2 * m - 1 ∨ x = 2 * m := hx.1.2
          omega
      have hE_empty : E = ∅ := by
        by_contra hne
        have hE_ne : E.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
        have hagt : m < a := by rcases ha_top with rfl | rfl <;> omega
        have hale : a ≤ 2 * m := by rcases ha_top with rfl | rfl <;> omega
        obtain ⟨π₁, π₂, h1, h2, hdiff⟩ :=
          two_matchings_of_extra (n := m) (by omega) hPm hagt hale hE_sub hE_disj hE_ne
        have hPE_inter : (insert a P ∪ E) ∩ Set.Icc 2 (2 * m) = insert a P ∪ E := by
          rw [← hsplit2]
          ext x; simp
        have hcongr : ∀ π : Equiv.Perm (Fin m), IsSumPerm S π ↔ IsSumPerm (insert a P ∪ E) π :=
          fun π => isSumPerm_congr (by rw [hsplit2, hPE_inter])
        rcases hS m (by omega) with ⟨σ, _, hσ⟩
        exact hdiff ((hσ π₁ ((hcongr π₁).mpr h1)).trans (hσ π₂ ((hcongr π₂).mpr h2)).symm)
      rw [hsplit2, hE_empty, Set.union_empty]
      exact ⟨a, by rcases ha_top with rfl | rfl <;> omega,
        by rcases ha_top with rfl | rfl <;> omega, hPm⟩

/-- (i) ⇒ (ii): direct consequence of `uniqueSumPerm_prefix`. -/
theorem uniqueSumPerm_imp_uniqueInDyadic {S : Set ℕ} (hS : HasUniqueSumPerm S) :
    HasUniqueInDyadic S := by
  intro n hn
  rcases uniqueSumPerm_prefix hS n hn with ⟨a, hgt, hle, seq, k, hseq, rfl, hPeq⟩
  have haS : seq k ∈ S := by
    have : seq k ∈ S ∩ Set.Icc 2 (2 * n) := by rw [hPeq]; exact ⟨k, le_rfl, rfl⟩
    exact this.1
  refine ⟨seq k, ⟨haS, hgt, hle⟩, ?_⟩
  intro x ⟨hxS, hxgt, hxle⟩
  have hxP : x ∈ S ∩ Set.Icc 2 (2 * n) := ⟨hxS, by omega, hxle⟩
  rw [hPeq] at hxP
  rcases hxP with ⟨i, hi, rfl⟩
  by_contra hne
  have hik : i ≠ k := fun h => hne (by rw [h])
  have hi_lt : i < k := by omega
  have h1 : 2 * seq i - 1 ≤ seq (i + 1) := hseq.two_mul_sub_one_le i
  have h2 : seq (i + 1) ≤ seq k := hseq.strictMono.monotone (by omega)
  omega

/-- Theorem 4: (i) ⇒ (iii) (for `S ⊆ ℤ_{>0}`, i.e. `∀ x ∈ S, 0 < x`). -/
theorem uniqueSumPerm_imp_canonicalSet {S : Set ℕ} (hpos : ∀ x ∈ S, 0 < x)
    (hS : HasUniqueSumPerm S) :
    IsCanonicalSet S :=
  uniqueInDyadic_imp_canonicalSet hpos (uniqueSumPerm_imp_uniqueInDyadic hS)

end SumPerm
