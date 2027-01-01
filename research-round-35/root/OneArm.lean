import Mathlib.Tactic.Linarith

namespace Round35.OneArm

-- A is the independence number on the side disjoint from the added whites.
-- The bound for M has already been adjusted by their number.
theorem single {A B M F U w v W V : ℤ}
    (limit : 2*M ≤ A+B+2)
    (one : A ≤ w+v) (two : B ≤ W+V)
    (f : A ≤ 2*F) (u : A-1 ≤ 2*U)
    (wd : w ≤ F) (vu : v ≤ U)
    (mixD : 1+F+V ≤ M) (mixU : 1+U+W ≤ M) :
    F = (A+1)/2 ∧ U = A/2 ∧ w = F ∧ v = U ∧
    W = (B+1)/2 ∧ V = B/2 := by
  omega

-- The remaining size pairs from Three and ExtraLeaves, up to order.
theorem sizes {a b τ : ℤ} (sum : a+b = τ-2)
    (pairs : (a = 2 ∧ (b = 4 ∨ b = 6)) ∨ (a = 3 ∧ b = 3) ∨
             (a = 4 ∧ (b = 2 ∨ b = 4 ∨ b = 6)) ∨
             (a = 6 ∧ (b = 2 ∨ b = 4 ∨ b = 6)))
    (ok : a ≠ 3 ∧ a ≠ 4 ∧ a ≠ 6) :
    a = 2 ∧ (τ = 8 ∨ τ = 10) := by
  omega

#print axioms single
#print axioms sizes

end Round35.OneArm
