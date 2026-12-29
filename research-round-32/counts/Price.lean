import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith

/-! Cost inequalities for SLP.md. Only types with positive remaining count
    occur in A. Counts, outputs and states are coerced to rationals.
    The unit term in excess is r times the cost 1/r. -/

namespace RunPrice
open Finset
variable {A V : Type} [Fintype A] [Fintype V] [DecidableEq V]
variable (p : A → V) (r : A → ℚ) (o : A → V → ℚ) (s t π : V → ℚ)

def excess (a : A) : ℚ :=
  1 + (∑ v, r a * o a v * π v) - r a * π (p a)

def Balanced : Prop :=
  ∀ v, s v + (∑ a, r a * o a v) =
    t v + ∑ a, if p a = v then r a else 0

theorem total (bal : Balanced p r o s t) :
    (∑ a, excess p r o π a) =
    Fintype.card A + ∑ v, (t v - s v) * π v := by
  have h (v : V) : (t v - s v) * π v =
      (∑ a, r a * o a v * π v) -
      ∑ a, (if p a = v then r a else 0) * π v := by
    rw [← sum_mul, ← sum_mul, ← sub_mul]
    have hx := bal v
    congr 1
    linarith
  simp_rw [h]
  rw [sum_sub_distrib, sum_comm, sum_comm (s := (univ : Finset V))]
  simp [excess, sum_sub_distrib, sum_add_distrib, ite_mul, add_sub_assoc]

theorem budget (bal : Balanced p r o s t)
    (space : ∀ v, (t v - s v) * π v ≤ 1) :
    (∑ a, excess p r o π a) ≤ (Fintype.card A : ℚ) + Fintype.card V := by
  rw [total p r o s t π bal]
  apply add_le_add_right
  simpa using sum_le_sum (s := univ) (fun v _ => space v)

/-- Zero prices on an ancestral set. Only an edge of multiplicity < H
    from its complement can lose a positive amount in its output sum. -/
theorem exit_bound (bal : Balanced p r o s t)
    (space : ∀ v, (t v - s v) * π v ≤ 1)
    (price : ∀ v, 0 ≤ π v ∧ π v ≤ 1)
    (opt : ∀ a, 0 ≤ excess p r o π a)
    (cnt : ∀ a, 0 ≤ r a) (out : ∀ a v, 0 ≤ o a v)
    (H : ℚ) (hH : 1 ≤ H) (X : V → Prop) [DecidablePred X]
    (closed : ∀ a v, H ≤ r a → o a v ≠ 0 → X v → X (p a))
    (k : A) (src : X (p k)) (leaves : ∀ v, X v → o k v = 0) :
    1 + (∑ v, r k * o k v * π v) ≤ Fintype.card A * H + Fintype.card V := by
  classical
  let θ := fun v => if X v then 0 else π v
  have hθ (v : V) : 0 ≤ θ v ∧ θ v ≤ 1 := by
    unfold θ
    split
    · exact ⟨le_rfl, zero_le_one⟩
    · exact price v
  have bound := budget p r o s t θ bal (by
    intro v
    by_cases hv : X v
    · simp [θ, hv]
    · simpa [θ, hv] using space v)
  have lo (a : A) : 0 ≤ excess p r o θ a + (H - 1) := by
    have h0 : 0 ≤ ∑ v, r a * o a v * θ v :=
      sum_nonneg fun v _ => mul_nonneg (mul_nonneg (cnt a) (out a v)) (hθ v).1
    by_cases hx : X (p a)
    · unfold excess
      have hz : θ (p a) = 0 := ite_eq_left hx
      rw [hz, mul_zero]
      linarith
    by_cases hr : H ≤ r a
    · have he : excess p r o θ a = excess p r o π a := by
        unfold excess
        rw [show θ (p a) = π (p a) from ite_eq_right hx]
        congr 2
        apply sum_congr rfl
        intro v _
        by_cases hv : X v
        · have hz : o a v = 0 := by
            by_contra hn
            exact hx (closed a v hr hn hv)
          simp [hz]
        · simp [θ, hv]
      rw [he]
      linarith [opt a]
    · unfold excess
      linarith [mul_le_mul_of_nonneg_left (hθ (p a)).2 (cnt a)]
  have one := single_le_sum (s := univ) (f := fun a => excess p r o θ a + (H - 1))
    (fun a _ => lo a) (mem_univ k)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at one
  have he : excess p r o θ k = 1 + ∑ v, r k * o k v * π v := by
    unfold excess
    rw [show θ (p k) = 0 from ite_eq_left src, mul_zero, sub_zero]
    congr 1
    apply sum_congr rfl
    intro v _
    by_cases hv : X v
    · simp [leaves v hv]
    · simp [θ, hv]
  rw [he] at one
  linarith

/-- Along a simple cycle, the prices at heads and tails cancel.
    The equation for side cost is multiplied by the positive count. -/
theorem cycle_bound (bal : Balanced p r o s t)
    (space : ∀ v, (t v - s v) * π v ≤ 1)
    (opt : ∀ a, 0 ≤ excess p r o π a)
    (S : Finset A) (head : A → V) (side : A → ℚ) (R : ℚ)
    (lower : ∀ a ∈ S, R ≤ r a)
    (diff : ∀ a ∈ S, r a * (side a + π (head a) - π (p a)) = excess p r o π a)
    (pos : ∀ a ∈ S, 0 < r a)
    (cycle : ∑ a ∈ S, π (head a) = ∑ a ∈ S, π (p a)) :
    R * ∑ a ∈ S, side a ≤ (Fintype.card A : ℚ) + Fintype.card V := by
  have h (a : A) (ha : a ∈ S) :
      R * (side a + π (head a) - π (p a)) ≤ excess p r o π a := by
    have ho := opt a
    rw [← diff a ha] at ho ⊢
    exact mul_le_mul_of_nonneg_right (lower a ha)
      (nonneg_of_mul_nonneg_right ho (pos a ha))
  have hs := sum_le_sum h
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, cycle, add_sub_cancel_right] at hs
  exact hs.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun a _ _ => opt a)).trans (budget p r o s t π bal space))

#print axioms cycle_bound
#print axioms total
#print axioms budget
#print axioms exit_bound
end RunPrice
