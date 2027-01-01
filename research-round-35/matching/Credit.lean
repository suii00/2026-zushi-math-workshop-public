import Mathlib.Tactic.Linarith

namespace Round35.Credit

-- The same b is used in both games, also for mixed table entries.
theorem seven {α F M z w c t r τ b : ℤ}
    (identity : z = 2*α-1-F-M)
    (cover : c = τ-2*t)
    (score : -8 ≤ 2*w+8*(F+M-2*α))
    (mass : w = 4*(c+r)+10*(t-r)+8*r+2*b)
    (used : 7*b ≤ c+r) :
    2*z ≤ 2*c+5*t+r+b ∧ 14*z ≤ 15*τ+5*t+8*r := by
  constructor <;> linarith

theorem elimination {z t r H τ : ℤ}
    (credit : 14*z ≤ 15*τ+5*t+8*r)
    (odd : z ≤ τ+t-r)
    (clique : 3*z+1+r+H ≤ 4*τ-5*t) :
    17*z+1+H ≤ 19*τ+7*r ∧ 8*z+1+6*r+H ≤ 9*τ ∧
    158*z+13+13*H ≤ 177*τ := by
  constructor
  · linarith
  constructor <;> linarith

theorem total {z d α τ H δ : ℤ}
    (games : 2*d ≤ z)
    (gain : 158*z+13+13*H ≤ 177*τ)
    (paired : z+1+δ ≤ α) :
    335*z+190+13*H+177*δ ≤ 177*(α+τ) ∧
    670*d+190+13*H+177*δ ≤ 177*(α+τ) := by
  constructor <;> linarith

-- Compare the two lower bounds by cross-multiplication.
theorem comparison : (34:ℤ)*177+12 = 670*9 := by decide

#print axioms seven
#print axioms elimination
#print axioms total
#print axioms comparison

end Round35.Credit
