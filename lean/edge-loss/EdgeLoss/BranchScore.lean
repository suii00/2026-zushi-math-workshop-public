module

public import Mathlib

@[expose] public section

/-!
# A cubic estimate from two rooted scores
The local hypotheses are verified by explicit plays in Branch.md.
-/

namespace EdgeLoss.Branch
open Finset

variable {ι : Type*} {s : Finset ι} {p q : ι → ℕ} {P Q : ℕ}

/-- A and B bound the largest and second largest scores.
For every entry other than the chosen maximum, use p² ≤ Bp. -/
theorem squares (a : ι) (ha : a ∈ s) (B : ℕ)
    (hb : B ≤ p a) (upper : ∀ i ∈ s, i ≠ a → p i ≤ B)
    (hP : p a ≤ P) (hQ : p a + B + 1 ≤ Q)
    (total : ∑ i ∈ s, p i ≤ 2*P) :
    (∑ i ∈ s, p i ^ 2) + P ≤ P*Q := by
  classical
  have h : ∑ i ∈ s.erase a, p i ^ 2 ≤ B * ∑ i ∈ s.erase a, p i := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hne,his⟩ := mem_erase.mp hi
    rw [sq]
    exact Nat.mul_le_mul_right _ (upper i his hne)
  rw [← sum_erase_add _ p ha] at total
  rw [← sum_erase_add _ _ ha]
  nlinarith [Nat.mul_le_mul_left B total, Nat.mul_le_mul_left P hQ,
    Nat.mul_le_mul_left (p a - B) hP, Nat.sub_add_cancel hb,
    Nat.mul_sub_left_distrib P (p a) B,
    Nat.mul_sub_left_distrib (p a) (p a) B]

theorem branch (hq : ∀ i ∈ s, q i ≤ P)
    (hs : (∑ i ∈ s, p i ^ 2) + P ≤ P*Q) :
    (∑ i ∈ s, p i ^ 2 * q i) + P ≤ P^2*Q := by
  have h : (∑ i ∈ s, p i ^ 2 * q i) ≤ (∑ i ∈ s, p i ^ 2)*P := by
    rw [sum_mul]
    exact sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hq i hi)
  nlinarith [Nat.mul_le_mul_right P hs, Nat.le_self_pow (by decide : 2 ≠ 0) P]

theorem unary {a b : ℕ} (hp : a+1 ≤ P) (hq : b ≤ Q) (pos : 1 ≤ Q) :
    a^2*b + P ≤ P^2*Q := by
  have h : a^2 + P ≤ P^2 := by nlinarith
  nlinarith [Nat.mul_le_mul_right Q h, Nat.mul_le_mul_left (a^2) hq,
    Nat.mul_le_mul_left P pos]

end EdgeLoss.Branch

#print axioms EdgeLoss.Branch.squares
#print axioms EdgeLoss.Branch.branch
#print axioms EdgeLoss.Branch.unary
