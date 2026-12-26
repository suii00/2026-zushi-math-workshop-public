import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find

namespace SumPerm

/-- A permutation `π` of `Fin n` (modeling `{1, ..., n}` via `i ↦ i.val + 1`)
is a sum-permutation for `S` if `(i + 1) + (π(i) + 1) ∈ S` for every `i`. -/
def IsSumPerm (S : Set ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, (i.val + 1) + ((π i).val + 1) ∈ S

/-- Condition (i): for every `n ≥ 1`, there is a unique sum-permutation of `[n]`. -/
def HasUniqueSumPerm (S : Set ℕ) : Prop :=
  ∀ n ≥ 1, ∃! π : Equiv.Perm (Fin n), IsSumPerm S π

/-- Condition (ii): for every `n ≥ 1`, the interval `(n, 2n]` contains a unique element of `S`. -/
def HasUniqueInDyadic (S : Set ℕ) : Prop :=
  ∀ n ≥ 1, ∃! a : ℕ, a ∈ S ∧ n < a ∧ a ≤ 2 * n

/-- Canonical sequence (0-indexed: `a 0 = 2` corresponds to `a₁ = 2` in the paper). -/
def IsCanonicalSeq (a : ℕ → ℕ) : Prop :=
  a 0 = 2 ∧ ∀ i, a (i + 1) = 2 * a i - 1 ∨ a (i + 1) = 2 * a i

/-- Condition (iii): `S = range a ∪ T` for a canonical sequence `a` and `T ⊆ {1}`. -/
def IsCanonicalSet (S : Set ℕ) : Prop :=
  ∃ (a : ℕ → ℕ) (T : Set ℕ), IsCanonicalSeq a ∧ T ⊆ {1} ∧ S = Set.range a ∪ T

/-- A finite canonical prefix with maximum element `m`. -/
def IsCanonicalPrefix (P : Set ℕ) (m : ℕ) : Prop :=
  ∃ (a : ℕ → ℕ) (k : ℕ), IsCanonicalSeq a ∧ a k = m ∧ P = {x | ∃ i ≤ k, a i = x}

/-! ### Basic properties of `IsSumPerm` -/

lemma isSumPerm_congr {S T : Set ℕ} {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : S ∩ Set.Icc 2 (2 * n) = T ∩ Set.Icc 2 (2 * n)) :
    IsSumPerm S π ↔ IsSumPerm T π := by
  constructor <;> intro hπ i
  · have hmem : (i.val + 1) + ((π i).val + 1) ∈ S ∩ Set.Icc 2 (2 * n) := by
      refine ⟨hπ i, ?_, ?_⟩ <;> omega
    rw [h] at hmem
    exact hmem.1
  · have hmem : (i.val + 1) + ((π i).val + 1) ∈ T ∩ Set.Icc 2 (2 * n) := by
      refine ⟨hπ i, ?_, ?_⟩ <;> omega
    rw [← h] at hmem
    exact hmem.1

lemma isSumPerm_symm {S : Set ℕ} {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsSumPerm S π) : IsSumPerm S π⁻¹ := by
  intro i
  have h := hπ (π⁻¹ i)
  change (π⁻¹ i).val + 1 + ((π (π.symm i)).val + 1) ∈ S at h
  rw [Equiv.apply_symm_apply, add_comm] at h
  exact h

lemma hasUniqueInDyadic_iff_ncard (S : Set ℕ) :
    HasUniqueInDyadic S ↔ ∀ n ≥ 1, (S ∩ Set.Ioc n (2 * n)).ncard = 1 := by
  constructor
  · intro h n hn
    rcases h n hn with ⟨a, ⟨haS, hlt, hle⟩, huniq⟩
    rw [Set.ncard_eq_one]
    refine ⟨a, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_singleton_iff]
    exact ⟨fun hx => huniq x hx, fun hx => hx ▸ ⟨haS, hlt, hle⟩⟩
  · intro h n hn
    have h1 := h n hn
    rw [Set.ncard_eq_one] at h1
    rcases h1 with ⟨a, ha⟩
    refine ⟨a, ?_, ?_⟩
    · have : a ∈ S ∩ Set.Ioc n (2 * n) := by rw [ha]; exact Set.mem_singleton a
      exact ⟨this.1, this.2.1, this.2.2⟩
    · intro x hx
      have : x ∈ S ∩ Set.Ioc n (2 * n) := ⟨hx.1, hx.2.1, hx.2.2⟩
      rw [ha] at this
      exact this

/-! ### Basic properties of `IsCanonicalSeq` and `IsCanonicalPrefix` -/

namespace IsCanonicalSeq

variable {a : ℕ → ℕ}

lemma ge_two (ha : IsCanonicalSeq a) : ∀ i, 2 ≤ a i
  | 0 => by rw [ha.1]
  | i + 1 => by
    have ih := ge_two ha i
    rcases ha.2 i with h | h <;> omega

lemma lt_succ (ha : IsCanonicalSeq a) (i : ℕ) : a i < a (i + 1) := by
  have h2 := ha.ge_two i
  rcases ha.2 i with h | h <;> omega

lemma strictMono (ha : IsCanonicalSeq a) : StrictMono a :=
  strictMono_nat_of_lt_succ ha.lt_succ

lemma le_two_mul (ha : IsCanonicalSeq a) (i : ℕ) : a (i + 1) ≤ 2 * a i := by
  rcases ha.2 i with h | h <;> omega

lemma two_mul_sub_one_le (ha : IsCanonicalSeq a) (i : ℕ) : 2 * a i - 1 ≤ a (i + 1) := by
  rcases ha.2 i with h | h <;> omega

lemma ge_add_two (ha : IsCanonicalSeq a) : ∀ i, i + 2 ≤ a i
  | 0 => by rw [ha.1]
  | i + 1 => by
    have ih := ge_add_two ha i
    have hlt := ha.lt_succ i
    omega

lemma exists_gt (ha : IsCanonicalSeq a) (n : ℕ) : ∃ i, n < a i :=
  ⟨n, by have := ha.ge_add_two n; omega⟩

lemma one_not_mem_range (ha : IsCanonicalSeq a) : (1 : ℕ) ∉ Set.range a := by
  rintro ⟨i, hi⟩
  have := ha.ge_two i
  omega

lemma pow_two : IsCanonicalSeq (fun i => 2 ^ (i + 1)) := by
  refine ⟨rfl, fun i => Or.inr ?_⟩
  dsimp only
  rw [Nat.pow_succ, Nat.mul_comm]

end IsCanonicalSeq

lemma isCanonicalSet_iff_sdiff (S : Set ℕ) :
    IsCanonicalSet S ↔ ∃ a : ℕ → ℕ, IsCanonicalSeq a ∧ S \ {1} = Set.range a := by
  constructor
  · rintro ⟨a, T, ha, hT, rfl⟩
    refine ⟨a, ha, ?_⟩
    ext x
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx | hx, hne⟩
      · exact hx
      · exact False.elim (hne (hT hx))
    · intro hx
      refine ⟨Or.inl hx, ?_⟩
      intro h1
      subst h1
      exact ha.one_not_mem_range hx
  · rintro ⟨a, ha, hS⟩
    refine ⟨a, S ∩ {1}, ha, Set.inter_subset_right, ?_⟩
    ext x
    by_cases hx : x = 1
    · subst hx
      simp [ha.one_not_mem_range]
    · have : x ∈ S \ {1} ↔ x ∈ Set.range a := by rw [hS]
      simpa [hx] using this

namespace IsCanonicalPrefix

lemma two_mem {P : Set ℕ} {m : ℕ} (hP : IsCanonicalPrefix P m) : 2 ∈ P := by
  rcases hP with ⟨a, k, ha, _, rfl⟩
  exact ⟨0, Nat.zero_le k, ha.1⟩

lemma max_mem {P : Set ℕ} {m : ℕ} (hP : IsCanonicalPrefix P m) : m ∈ P := by
  rcases hP with ⟨a, k, _, hm, rfl⟩
  exact ⟨k, le_rfl, hm⟩

lemma le_max {P : Set ℕ} {m : ℕ} (hP : IsCanonicalPrefix P m) {x : ℕ} (hx : x ∈ P) : x ≤ m := by
  rcases hP with ⟨a, k, ha, rfl, rfl⟩
  rcases hx with ⟨i, hi, rfl⟩
  exact ha.strictMono.monotone hi

lemma ge_two_of_mem {P : Set ℕ} {m : ℕ} (hP : IsCanonicalPrefix P m) {x : ℕ} (hx : x ∈ P) :
    2 ≤ x := by
  rcases hP with ⟨a, k, ha, _, rfl⟩
  rcases hx with ⟨i, _, rfl⟩
  exact ha.ge_two i

lemma singleton_two : IsCanonicalPrefix ({2} : Set ℕ) 2 := by
  refine ⟨fun i => 2 ^ (i + 1), 0, IsCanonicalSeq.pow_two, rfl, ?_⟩
  ext x
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Nat.le_zero]
  constructor
  · rintro rfl; exact ⟨0, rfl, rfl⟩
  · rintro ⟨i, rfl, rfl⟩; rfl

lemma insert_next {P : Set ℕ} {m c : ℕ} (hP : IsCanonicalPrefix P m)
    (hc : c = 2 * m - 1 ∨ c = 2 * m) :
    IsCanonicalPrefix (insert c P) c := by
  rcases hP with ⟨a, k, ha, hm, rfl⟩
  let a' : ℕ → ℕ := fun i => if i ≤ k then a i else c * 2 ^ (i - (k + 1))
  have ha' : IsCanonicalSeq a' := by
    refine ⟨?_, ?_⟩
    · simp [a', ha.1]
    · intro i
      by_cases h1 : i + 1 ≤ k
      · have h0 : i ≤ k := by omega
        simp only [a', h1, h0, ↓reduceIte]
        exact ha.2 i
      · by_cases h0 : i ≤ k
        · have hik : i = k := by omega
          subst i
          have hnot : ¬ (k + 1 ≤ k) := by omega
          simp only [a', le_rfl, hnot, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, hm]
          exact hc
        · have hnot1 : ¬ (i + 1 ≤ k) := by omega
          simp only [a', hnot1, h0, ↓reduceIte]
          right
          have hsub : i + 1 - (k + 1) = (i - (k + 1)) + 1 := by omega
          rw [hsub, Nat.pow_succ, Nat.mul_comm (2 ^ _) 2, ← Nat.mul_assoc, Nat.mul_comm c 2,
            Nat.mul_assoc]
  refine ⟨a', k + 1, ha', ?_, ?_⟩
  · have hnot : ¬ (k + 1 ≤ k) := by omega
    simp [a', hnot]
  · ext x
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨k + 1, le_rfl, by simp [a']⟩
      · exact ⟨i, by omega, by simp [a', hi]⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases hik : i ≤ k
      · exact Or.inr ⟨i, hik, by simp [a', hik]⟩
      · have hik' : i = k + 1 := by omega
        subst hik'
        exact Or.inl (by simp [a'])

end IsCanonicalPrefix

end SumPerm
