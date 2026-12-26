# Blind read-back input: Lean code only

The following are dependency definitions and theorem statements. No informal statement or intended interpretation is supplied.

## Dependency module `Def_SumPerm_Defs`

```lean
-- Generated mechanically from Stage 1/2 Lean facts; do not hand-split.
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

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







/-! ### Basic properties of `IsCanonicalSeq` and `IsCanonicalPrefix` -/

namespace IsCanonicalSeq

variable {a : ℕ → ℕ}

















lemma pow_two : IsCanonicalSeq (fun i => 2 ^ (i + 1)) := by
  refine ⟨rfl, fun i => Or.inr ?_⟩
  dsimp only
  rw [Nat.pow_succ, Nat.mul_comm]

end IsCanonicalSeq



namespace IsCanonicalPrefix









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
```

## Dependency module `Def_SumPerm_Reflection`

```lean
-- Generated mechanically from Stage 1/2 Lean facts; do not hand-split.
import Definitions.Def_SumPerm_Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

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





















end SumPerm
```

## Dependency module `Def_SumPerm_TwoMatching`

```lean
-- Generated mechanically from Stage 1/2 Lean facts; do not hand-split.
import Definitions.Def_SumPerm_Reflection
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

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













end SumPerm
```

## Dependency module `Def_SumPerm_Main`

```lean
-- Generated mechanically from Stage 1/2 Lean facts; do not hand-split.
import Definitions.Def_SumPerm_TwoMatching
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace SumPerm





/-! ### Concrete canonical families -/





/-! ### Corollary 3: Determinant of the sum-indicator matrix is `±1` -/

/-- The `n × n` integer indicator matrix `A_n(S)` with `(i, j)`-entry `1` iff
`(i + 1) + (j + 1) ∈ S`, and `0` otherwise. -/
noncomputable def sumMatrix (S : Set ℕ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  letI := Classical.decPred (· ∈ S)
  Matrix.of fun i j => if (i.val + 1) + (j.val + 1) ∈ S then (1 : ℤ) else 0





/-! ### Corollary 3 (refined): Fixed-point sign formula `det A_n(S) = (-1)^((n - F(n))/2)` -/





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



/-- The set of restrictions `S ∩ [2, 2N]` as `S` ranges over all canonical sets. -/
def canonicalRestrictions (N : ℕ) : Set (Set ℕ) :=
  {P : Set ℕ | ∃ S : Set ℕ, IsCanonicalSet S ∧ S ∩ Set.Icc 2 (2 * N) = P}

/-- The unique canonical prefix `P(m)` with maximum `m` (for `m ≥ 2`, and `∅` otherwise). -/
noncomputable def canonicalPrefixOf (m : ℕ) : Set ℕ :=
  if h : 2 ≤ m then (exists_canonicalPrefix m h).choose else ∅













end SumPerm
```

## Declaration `SumPerm.classification_iff_ncard`

### Preamble

```lean
-- Generated mechanically from Stage 1/2 Lean facts; do not hand-split.
import Definitions.Def_SumPerm_Main
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open SumPerm
```

### Formal statement

```lean
theorem SumPerm.classification_iff_ncard {S : Set ℕ} (hpos : ∀ x ∈ S, 0 < x) :
    (HasUniqueSumPerm S ↔ ∀ n ≥ 1, (S ∩ Set.Ioc n (2 * n)).ncard = 1) ∧
    ((∀ n ≥ 1, (S ∩ Set.Ioc n (2 * n)).ncard = 1) ↔ IsCanonicalSet S) := by sorry
```

## Declaration `SumPerm.canonicalSet_imp_uniqueInDyadic`

### Preamble

```lean
-- Generated mechanically from Stage 1/2 Lean facts; do not hand-split.
import Definitions.Def_SumPerm_Main
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open SumPerm
```

### Formal statement

```lean
theorem SumPerm.canonicalSet_imp_uniqueInDyadic {S : Set ℕ} (hS : IsCanonicalSet S) :
    HasUniqueInDyadic S := by sorry
```

## Declaration `SumPerm.reflection_unique`

### Preamble

```lean
-- Generated mechanically from Stage 1/2 Lean facts; do not hand-split.
import Definitions.Def_SumPerm_Main
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open SumPerm
```

### Formal statement

```lean
theorem SumPerm.reflection_unique :
    ∀ n : ℕ, 1 ≤ n → ∀ {S P : Set ℕ} {a : ℕ},
      IsCanonicalPrefix P a → n < a → a ≤ 2 * n →
      S ∩ Set.Icc 2 (2 * n) = P →
      ∃! π : Equiv.Perm (Fin n), IsSumPerm S π := by sorry
```

## Declaration `SumPerm.reflection_structure`

### Preamble

```lean
-- Generated mechanically from Stage 1/2 Lean facts; do not hand-split.
import Definitions.Def_SumPerm_Main
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open SumPerm
```

### Formal statement

```lean
theorem SumPerm.reflection_structure {S P : Set ℕ} {a n : ℕ}
    (hn : 1 ≤ n) (hP : IsCanonicalPrefix P a) (hgt : n < a) (hle : a ≤ 2 * n)
    (hSP : S ∩ Set.Icc 2 (2 * n) = P)
    {π : Equiv.Perm (Fin n)} (hπ : IsSumPerm S π)
    {π' : Equiv.Perm (Fin (a - n - 1))} (hπ' : IsSumPerm P π') :
    (∀ i : Fin n, a - n - 1 ≤ i.val → (π i).val = a - 2 - i.val) ∧
    (∀ i : Fin n, (hi : i.val < a - n - 1) → (π i).val = (π' ⟨i.val, hi⟩).val) := by sorry
```

## Declaration `SumPerm.canonicalSet_reflection_recursion`

### Preamble

```lean
-- Generated mechanically from Stage 1/2 Lean facts; do not hand-split.
import Definitions.Def_SumPerm_Main
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open SumPerm
```

### Formal statement

```lean
theorem SumPerm.canonicalSet_reflection_recursion {S : Set ℕ} (hS : IsCanonicalSet S)
    {n a : ℕ} (hn : 1 ≤ n) (haS : a ∈ S) (hgt : n < a) (hle : a ≤ 2 * n)
    {π : Equiv.Perm (Fin n)} (hπ : IsSumPerm S π)
    {π' : Equiv.Perm (Fin (a - n - 1))} (hπ' : IsSumPerm S π') :
    (∀ i : Fin n, a - n - 1 ≤ i.val → (π i).val = a - 2 - i.val) ∧
    (∀ i : Fin n, (hi : i.val < a - n - 1) → (π i).val = (π' ⟨i.val, hi⟩).val) := by sorry
```

## Declaration `SumPerm.det_sumMatrix_eq_neg_one_pow`

### Preamble

```lean
-- Generated mechanically from Stage 1/2 Lean facts; do not hand-split.
import Definitions.Def_SumPerm_Main
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open SumPerm
```

### Formal statement

```lean
theorem SumPerm.det_sumMatrix_eq_neg_one_pow {S : Set ℕ} {n : ℕ} {π : Equiv.Perm (Fin n)}
    (huniq : ∃! σ : Equiv.Perm (Fin n), IsSumPerm S σ) (hπ : IsSumPerm S π) :
    Even (n - (Finset.univ.filter (fun i : Fin n => π i = i)).card) ∧
    (sumMatrix S n).det =
      (-1 : ℤ) ^ ((n - (Finset.univ.filter (fun i : Fin n => π i = i)).card) / 2) := by sorry
```

## Declaration `SumPerm.two_matchings_of_extra`

### Preamble

```lean
-- Generated mechanically from Stage 1/2 Lean facts; do not hand-split.
import Definitions.Def_SumPerm_Main
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open SumPerm
```

### Formal statement

```lean
theorem SumPerm.two_matchings_of_extra {P E : Set ℕ} {a n : ℕ}
    (hn : 2 ≤ n) (hP : IsCanonicalPrefix P a) (hgt : n < a) (hle : a ≤ 2 * n)
    (hE_sub : E ⊆ {2 * n - 1, 2 * n}) (hE_disj : ∀ x ∈ E, x ∉ P) (hE_ne : E.Nonempty) :
    ∃ π₁ π₂ : Equiv.Perm (Fin n), IsSumPerm (P ∪ E) π₁ ∧ IsSumPerm (P ∪ E) π₂ ∧ π₁ ≠ π₂ := by sorry
```

## Declaration `SumPerm.uniqueSumPerm_imp_canonicalSet`

### Preamble

```lean
-- Generated mechanically from Stage 1/2 Lean facts; do not hand-split.
import Definitions.Def_SumPerm_Main
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open SumPerm
```

### Formal statement

```lean
theorem SumPerm.uniqueSumPerm_imp_canonicalSet {S : Set ℕ} (hpos : ∀ x ∈ S, 0 < x)
    (hS : HasUniqueSumPerm S) :
    IsCanonicalSet S := by sorry
```

## Declaration `SumPerm.uniqueInDyadic_imp_canonicalSet`

### Preamble

```lean
-- Generated mechanically from Stage 1/2 Lean facts; do not hand-split.
import Definitions.Def_SumPerm_Main
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open SumPerm
```

### Formal statement

```lean
theorem SumPerm.uniqueInDyadic_imp_canonicalSet {S : Set ℕ} (hpos : ∀ x ∈ S, 0 < x)
    (hS : HasUniqueInDyadic S) :
    IsCanonicalSet S := by sorry
```

## Declaration `SumPerm.canonicalPrefix_unique`

### Preamble

```lean
-- Generated mechanically from Stage 1/2 Lean facts; do not hand-split.
import Definitions.Def_SumPerm_Main
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open SumPerm
```

### Formal statement

```lean
theorem SumPerm.canonicalPrefix_unique (m : ℕ) :
    ∀ P₁ P₂ : Set ℕ,
      IsCanonicalPrefix P₁ m → IsCanonicalPrefix P₂ m → P₁ = P₂ := by sorry
```

## Declaration `SumPerm.goodRestrictions_bijOn`

### Preamble

```lean
-- Generated mechanically from Stage 1/2 Lean facts; do not hand-split.
import Definitions.Def_SumPerm_Main
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open SumPerm
```

### Formal statement

```lean
theorem SumPerm.goodRestrictions_bijOn {N : ℕ} (hN : 1 ≤ N) :
    Set.BijOn canonicalPrefixOf (Set.Ioc N (2 * N))
      {P : Set ℕ | ∃ S : Set ℕ, (∀ x ∈ S, 0 < x) ∧ HasUniqueSumPerm S ∧
        S ∩ Set.Icc 2 (2 * N) = P} := by sorry
```

## Declaration `SumPerm.goodRestrictions_ncard`

### Preamble

```lean
-- Generated mechanically from Stage 1/2 Lean facts; do not hand-split.
import Definitions.Def_SumPerm_Main
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open SumPerm
```

### Formal statement

```lean
theorem SumPerm.goodRestrictions_ncard {N : ℕ} (hN : 1 ≤ N) :
    ({P : Set ℕ | ∃ S : Set ℕ, (∀ x ∈ S, 0 < x) ∧ HasUniqueSumPerm S ∧
      S ∩ Set.Icc 2 (2 * N) = P}).ncard = N := by sorry
```
