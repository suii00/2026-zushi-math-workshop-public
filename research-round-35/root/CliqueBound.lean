import Mathlib.Tactic.Linarith

namespace Round35.Clique

-- Counts after removing complete factors. K counts free factors, b matched ones.
theorem triangle {n α τ ν t k K b L₀ L₁ h P J r w z : ℤ}
    (size : n = α + τ) (gap : t = τ - ν)
    (cost : 2*z ≤ w + 4*(α-h-K-b))
    (pairs : P+J = ν-k-b)
    (black : n-2*k-K-b-h = P+2*J+r-K+b)
    (weight : w = 2*P+6*J+4*(r-K)+2*K+4*b-2*(b-L₁))
    (independent : α-h ≤ K+2*b)
    (large : K+b+L₀+L₁ ≤ k) :
    z + 2*K + 3*L₀ + 2*L₁ ≤ τ+t+b := by
  linarith

-- F and M denote maxima for the two prescribed initial operations.
theorem three {F M α z τ t u r s K b e L₀ L₁ ε : ℤ}
    (gap : α = τ-2*t+u) (loss : z = 2*α-1-F-M)
    (first : z + 2*K + 3*L₀ + 2*L₁ ≤ τ+t+b)
    (second : 2*u+s+e+2*(r-K)-1 ≤ F+M)
    (third : z+1+ε ≤ τ-2*t+r+s) :
    3*z+1+r+(e-b+3*L₀+2*L₁+ε) ≤ 4*τ-5*t := by
  linarith

theorem global {α τ d z t r H δ : ℤ}
    (two : 2*d ≤ z) (odd : z ≤ τ+t)
    (clique : 3*z+1+r+H ≤ 4*τ-5*t)
    (pair : z+1+δ ≤ α) :
    8*z+1+r+H ≤ 9*τ ∧ 17*z+10+r+H+9*δ ≤ 9*(α+τ) ∧
    34*d+10+r+H+9*δ ≤ 9*(α+τ) := by
  constructor
  · linarith
  constructor <;> linarith

-- If the upper bound on z is less than (c+r)+1, integer z gives (P).
theorem sufficient {z τ t r H : ℤ}
    (clique : 3*z+1+r+H ≤ 4*τ-5*t)
    (test : τ+t ≤ 4*r+3+H) :
    z ≤ τ-2*t+r := by
  by_contra! bad
  have : τ-2*t+r+1 ≤ z := bad
  linarith

#print axioms triangle
#print axioms three
#print axioms global
#print axioms sufficient

end Round35.Clique
