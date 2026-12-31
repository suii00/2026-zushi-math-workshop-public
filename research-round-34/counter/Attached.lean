import Mathlib.Tactic.Linarith

namespace Attached

/-- The matching used after deleting the boxes need not be maximum. -/
theorem reduction {n α ν c t a q β q' y k n₀ p j r h w x₁ x₂ F M d : ℤ}
    (num : n₀ = n - 2*k - a - β)
    (size : k = 2*a - q + 2*β - q')
    (pairs : p + j = ν - k - β)
    (outside : n₀ - h = p + 2*j + r - a + β)
    (weight : w = 2*p+6*j+4*(r-a+β)+2*(a+β)-4*(β-q'-y))
    (gap : t = n-α-ν) (ordinary : c = ν-t)
    (targets : α ≤ h+k+β)
    (score : -4 ≤ (w+4*(x₁-h-a-β)) + (w+4*(x₂-h-a-β)))
    (first : x₁ ≤ F) (both : x₂ ≤ M)
    (playD : d ≤ α-F) (playU : d ≤ α-1-M) :
    2*d ≤ c+3*t-a-q+2*β+q'+2*y := by
  linarith

theorem price (z β q' y e l h j : ℤ) :
    11*z-(2*(e+l)+3*h+6*j+6*β+3*q'+2*y) =
    11*(z-e-l-h-2*j)+9*(e-β)+9*l+8*h+16*j+3*(β-q'-y)+y := by
  linarith

theorem bound {α τ c d t r s a q β q' y e l h j z : ℤ}
    (cover : τ = c+2*t)
    (gain : e+l+h+2*j ≤ z) (reach : β ≤ e)
    (families : q'+y ≤ β)
    (ll : 0 ≤ l) (hh : 0 ≤ h) (yy : 0 ≤ y)
    (small : 2*d ≤ c+3*t-a-q+2*β+q'+2*y)
    (ports : 6*(r-a)+3*(a-q)+4*y ≤ 3*(t-r)+2*(s+e+l)+3*h+6*j)
    (marks : 2*d ≤ 2*c-s-z)
    (paired : 2*d+1 ≤ c+r+s)
    (odd : 2*d ≤ c+3*t) (half : 2*d+1 ≤ α) :
    79*d+5+8*j ≤ 45*τ ∧ 169*d+50+8*j ≤ 45*(α+τ) ∧
    (2*d+2 ≤ α → 169*d+95+8*j ≤ 45*(α+τ)) := by
  have cost := price z β q' y e l h j
  have step : 6*d+16*j ≤ 3*c+12*t-9*r+2*s+11*z := by linarith
  have total : 158*d+9+16*j ≤ 90*τ := by linarith
  omega

#print axioms reduction
#print axioms price
#print axioms bound

end Attached
