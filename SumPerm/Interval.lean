import SumPerm.Defs

namespace SumPerm

/-- Lemma 1 (canonical sequence version): every canonical sequence has a unique element
in `(n, 2n]` for every `n ≥ 1`. -/
lemma canonicalSeq_unique_in_dyadic {a : ℕ → ℕ} (ha : IsCanonicalSeq a) {n : ℕ} (hn : 1 ≤ n) :
    ∃! k : ℕ, n < a k ∧ a k ≤ 2 * n := by
  classical
  have hex : ∃ i, n < a i := ha.exists_gt n
  let k := Nat.find hex
  have hk_gt : n < a k := Nat.find_spec hex
  have hk_le : a k ≤ 2 * n := by
    cases hk : k with
    | zero =>
      rw [ha.1]
      omega
    | succ j =>
      have hj : a j ≤ n := by
        have hmin := Nat.find_min hex (m := j) (by omega)
        omega
      have hstep := ha.le_two_mul j
      omega
  refine ⟨k, ⟨hk_gt, hk_le⟩, ?_⟩
  intro i ⟨hi_gt, hi_le⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Nat.find_min hex hlt hi_gt
  · have hstep1 : a (k + 1) ≤ a i := ha.strictMono.monotone (by omega)
    have hstep2 : 2 * a k - 1 ≤ a (k + 1) := ha.two_mul_sub_one_le k
    omega

/-- Lemma 1: (iii) ⇒ (ii). -/
theorem canonicalSet_imp_uniqueInDyadic {S : Set ℕ} (hS : IsCanonicalSet S) :
    HasUniqueInDyadic S := by
  rw [isCanonicalSet_iff_sdiff] at hS
  rcases hS with ⟨a, ha, hrange⟩
  intro n hn
  rcases canonicalSeq_unique_in_dyadic ha hn with ⟨k, ⟨hgt, hle⟩, huniq⟩
  have hmem : a k ∈ S := by
    have : a k ∈ S \ {1} := by rw [hrange]; exact ⟨k, rfl⟩
    exact this.1
  refine ⟨a k, ⟨hmem, hgt, hle⟩, ?_⟩
  intro x ⟨hxS, hxgt, hxle⟩
  have hxne1 : x ≠ 1 := by omega
  have hxrange : x ∈ Set.range a := by
    rw [← hrange]
    exact ⟨hxS, hxne1⟩
  rcases hxrange with ⟨i, rfl⟩
  have hik : i = k := huniq i ⟨hxgt, hxle⟩
  rw [hik]

/-- Prefix truncation lemma (used in Lemma 2 and Lemma 3):
if `P` is a canonical prefix with maximum `m > n'` and `n' ≥ 1`, then `P ∩ [2, 2n']`
is a canonical prefix whose maximum `m'` lies in `(n', 2n']`. -/
lemma canonicalPrefix_inter_le {P : Set ℕ} {m n' : ℕ}
    (hP : IsCanonicalPrefix P m) (hn' : 1 ≤ n') (hlt : n' < m) :
    ∃ m', n' < m' ∧ m' ≤ 2 * n' ∧ IsCanonicalPrefix (P ∩ Set.Icc 2 (2 * n')) m' := by
  classical
  rcases hP with ⟨a, k, ha, rfl, rfl⟩
  have hex : ∃ i, n' < a i := ⟨k, hlt⟩
  let j := Nat.find hex
  have hj_gt : n' < a j := Nat.find_spec hex
  have hj_le_k : j ≤ k := Nat.find_min' hex hlt
  have hj_le_2n' : a j ≤ 2 * n' := by
    cases hj : j with
    | zero =>
      rw [ha.1]
      omega
    | succ r =>
      have hr : a r ≤ n' := by
        have hmin := Nat.find_min hex (m := r) (by omega)
        omega
      have hstep := ha.le_two_mul r
      omega
  refine ⟨a j, hj_gt, hj_le_2n', a, j, ha, rfl, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, _, hle⟩
    refine ⟨i, ?_, rfl⟩
    by_contra hgt
    have hj1 : j + 1 ≤ i := by omega
    have hstep1 : a (j + 1) ≤ a i := ha.strictMono.monotone hj1
    have hstep2 : 2 * a j - 1 ≤ a (j + 1) := ha.two_mul_sub_one_le j
    omega
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i, le_trans hi hj_le_k, rfl⟩, ha.ge_two i, ?_⟩
    exact le_trans (ha.strictMono.monotone hi) hj_le_2n'

/-- Proposition 5: (ii) ⇒ (iii) (for `S ⊆ ℤ_{>0}`, i.e. `∀ x ∈ S, 0 < x`). -/
theorem uniqueInDyadic_imp_canonicalSet {S : Set ℕ} (hpos : ∀ x ∈ S, 0 < x)
    (hS : HasUniqueInDyadic S) :
    IsCanonicalSet S := by
  classical
  rw [isCanonicalSet_iff_sdiff]
  let next : ℕ → ℕ := fun m =>
    if h : 1 ≤ m then (hS m h).choose else 2
  have next_spec : ∀ m, 1 ≤ m → next m ∈ S ∧ m < next m ∧ next m ≤ 2 * m := by
    intro m hm
    simp only [next, hm, ↓reduceDIte]
    exact (hS m hm).choose_spec.1
  have next_uniq : ∀ m, 1 ≤ m → ∀ x, x ∈ S ∧ m < x ∧ x ≤ 2 * m → x = next m := by
    intro m hm x hx
    simp only [next, hm, ↓reduceDIte]
    exact (hS m hm).choose_spec.2 x hx
  let a : ℕ → ℕ := Nat.rec 2 (fun _ prev => next prev)
  have ha0 : a 0 = 2 := rfl
  have ha_ge2 : ∀ i, 2 ≤ a i := by
    intro i
    induction i with
    | zero => simp [a]
    | succ i ih =>
      have hspec := next_spec (a i) (by omega)
      change 2 ≤ next (a i)
      omega
  have ha_mem : ∀ i, a i ∈ S := by
    intro i
    induction i with
    | zero =>
      have h1 := next_spec 1 le_rfl
      have : next 1 = 2 := by omega
      rw [ha0, ← this]
      exact h1.1
    | succ i _ =>
      exact (next_spec (a i) (by have := ha_ge2 i; omega)).1
  have ha_step : ∀ i, a (i + 1) = 2 * a i - 1 ∨ a (i + 1) = 2 * a i := by
    intro i
    have hge := ha_ge2 i
    have hspec := next_spec (a i) (by omega)
    change next (a i) = 2 * a i - 1 ∨ next (a i) = 2 * a i
    have hprev : a i = next (a i - 1) :=
      next_uniq (a i - 1) (by omega) (a i) ⟨ha_mem i, by omega, by omega⟩
    by_contra hnot
    have hle : next (a i) ≤ 2 * (a i - 1) := by omega
    have heq : next (a i) = next (a i - 1) :=
      next_uniq (a i - 1) (by omega) (next (a i)) ⟨hspec.1, by omega, hle⟩
    omega
  have ha : IsCanonicalSeq a := ⟨ha0, ha_step⟩
  refine ⟨a, ha, ?_⟩
  ext x
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro ⟨hxS, hxne1⟩
    by_cases hx0 : x = 0
    · exfalso
      have := hpos x hxS
      omega
    · by_cases hx2 : x = 2
      · exact ⟨0, hx2.symm⟩
      · have hxge3 : 3 ≤ x := by omega
        have hex : ∃ i : ℕ, x ≤ a i := by
          rcases ha.exists_gt x with ⟨i, hi⟩
          exact ⟨i, by omega⟩
        let j : ℕ := @Nat.find (fun i => x ≤ a i) (Classical.decPred _) hex
        have hj_ge : x ≤ a j := @Nat.find_spec (fun i => x ≤ a i) (Classical.decPred _) hex
        cases hj : j with
        | zero =>
          rw [hj, ha0] at hj_ge
          omega
        | succ r =>
          have hr_lt : a r < x := by
            have hmin := @Nat.find_min (fun i => x ≤ a i) (Classical.decPred _) hex r (by omega)
            omega
          have hr_ge2 := ha_ge2 r
          rw [hj] at hj_ge
          have hle2 : x ≤ 2 * a r := le_trans hj_ge (ha.le_two_mul r)
          have hxeq : x = next (a r) :=
            next_uniq (a r) (by omega) x ⟨hxS, hr_lt, hle2⟩
          exact ⟨r + 1, hxeq.symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨ha_mem i, ?_⟩
    have := ha_ge2 i
    omega

end SumPerm
