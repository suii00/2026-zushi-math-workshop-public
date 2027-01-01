import Mathlib.Tactic.Linarith

namespace Round35.Half

theorem score {α F M z τ c t r w : ℤ}
    (formula : z = 2*α-1-F-M)
    (cover : c = τ-2*t)
    (mass : w = 2*(c+r)+4*(t-r)+4*r)
    (games : -4 ≤ 2*w+4*(F+M-2*α)) :
    z ≤ τ+r := by
  linarith

theorem half {d z τ t r : ℤ}
    (pair : 2*d ≤ z)
    (single : z ≤ τ+r)
    (cycle : z ≤ τ+t-r) :
    2*z ≤ 2*τ+t ∧ 4*d ≤ 2*τ+t := by
  constructor <;> linarith

theorem eliminate {z τ t r H : ℤ}
    (single : z ≤ τ+r)
    (cycle : z ≤ τ+t-r)
    (cliques : 3*z+1+r+H ≤ 4*τ-5*t) :
    14*z+1+H ≤ 15*τ := by
  linarith

theorem ratio {z d τ α H δ : ℤ}
    (games : 2*d ≤ z)
    (nhood : z+1+δ ≤ α)
    (bound : 14*z+1+H ≤ 15*τ) :
    29*z+16+H+15*δ ≤ 15*(α+τ) ∧ 58*d+16+H+15*δ ≤ 15*(α+τ) := by
  constructor <;> linarith

theorem comparison : (112:ℤ)*15+2 = 58*29 := by decide

#print axioms score
#print axioms half
#print axioms eliminate
#print axioms ratio
#print axioms comparison

end Round35.Half
