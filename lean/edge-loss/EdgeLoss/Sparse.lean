module

public import Mathlib

@[expose] public section

/-!
# 問題13　次数の低い頂点の近傍数

第21巡「When one edge matters in fool's solitaire」第3節の `B` の評価。
各部分集合に重み `16^(m - |S|)` を与えて自然数のまま二項展開する。
`17^8 ≤ 2 * 16^8` を使うと、床を含めて全ての `m ≤ n` に適用できる。
-/

namespace EdgeLoss.Sparse

open Finset Filter

/-- 大きさ `d` 以下の部分集合を数えるための重み付き上界。 -/
theorem weighted (m d : ℕ) :
    Nat.card {S : Finset (Fin m) // S.card ≤ d} * 16 ^ m ≤ 16 ^ d * 17 ^ m := by
  have hbin : ∑ S : Finset (Fin m), 16 ^ (m - S.card) = (17 : ℕ) ^ m := by
    simpa [Finset.card_compl] using
      (Fintype.prod_add (fun _ : Fin m => (1 : ℕ)) (fun _ => 16)).symm
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hbin]
  let small := {S ∈ (univ : Finset (Finset (Fin m))) | S.card ≤ d}
  calc
    _ = ∑ _S ∈ small, 16 ^ m := by simp [small]
    _ ≤ ∑ S ∈ small, 16 ^ d * 16 ^ (m - S.card) := by
      apply sum_le_sum
      intro S hS
      have h : S.card ≤ d := by simpa [small] using hS
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ S : Finset (Fin m), 16 ^ d * 16 ^ (m - S.card) :=
      sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [mul_sum]

theorem bound_all {m n : ℕ} (hm : m ≤ n) :
    Nat.card {S : Finset (Fin m) // S.card ≤ n / 100} ≤ 2 ^ (n / 4) := by
  by_cases hn : n < 100
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.div_eq_of_lt hn]
    have hempty : {S ∈ (univ : Finset (Finset (Fin m))) | S.card ≤ 0} = {∅} := by
      ext S
      simp
    rw [hempty, card_singleton]
    exact Nat.one_le_pow _ _ (by decide)
  let N := Nat.card {S : Finset (Fin m) // S.card ≤ n / 100}
  apply (Nat.pow_le_pow_iff_left (show 8 ≠ 0 by decide)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (16 ^ m : ℕ) ^ 8 by positivity)
  calc
    N ^ 8 * (16 ^ m) ^ 8 = (N * 16 ^ m) ^ 8 := (mul_pow _ _ _).symm
    _ ≤ (16 ^ (n / 100) * 17 ^ m) ^ 8 := Nat.pow_le_pow_left (weighted m _) _
    _ = (16 ^ (n / 100)) ^ 8 * (17 ^ 8) ^ m := by rw [mul_pow, pow_right_comm 17]
    _ ≤ (16 ^ (n / 100)) ^ 8 * (2 * 16 ^ 8) ^ m :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
    _ = 2 ^ (4 * (n / 100) * 8 + m) * (16 ^ m) ^ 8 := by
      rw [mul_pow, ← mul_assoc, pow_right_comm 16 8 m, pow_add,
        pow_mul 2 _ 8, pow_mul 2 4]
      rfl
    _ ≤ (2 ^ (n / 4)) ^ 8 * (16 ^ m) ^ 8 := by
      rw [← pow_mul 2]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem bound :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n →
      Nat.card {S : Finset (Fin m) // S.card ≤ n / 100} ≤ 2 ^ (n / 4) :=
  Eventually.of_forall fun _ _ hm => bound_all hm

#print axioms EdgeLoss.Sparse.bound_all
#print axioms EdgeLoss.Sparse.bound

end EdgeLoss.Sparse
