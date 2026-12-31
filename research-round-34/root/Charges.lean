import Mathlib.Tactic.Linarith

namespace Charges

/-- ρ sums 4 α(Q) - 3 k(Q) over removed components.
    f counts the matched five-vertex components charged only two. -/
theorem boxes {n α ν c t a β f k ρ n₀ p j r h w x₁ x₂ F M d : ℤ}
    (num : n₀ = n - 2*k - a - β) (pairs : p + j = ν - k - β)
    (outside : n₀ - h = p + 2*j + r - a + β)
    (weight : w = 2*p+6*j+4*(r-a+β)+2*(a+β)-4*f)
    (gap : t = n-α-ν) (ordinary : c = ν-t)
    (targets : 4*(α-h-β) ≤ ρ+3*k)
    (score : -4 ≤ (w+4*(x₁-h-a-β)) + (w+4*(x₂-h-a-β)))
    (first : x₁ ≤ F) (both : x₂ ≤ M)
    (playD : d ≤ α-F) (playU : d ≤ α-1-M) :
    2*d ≤ c+3*t-3*a+ρ+2*β-2*f := by
  linarith

/-- The excess on the right also counts surplus exits. -/
theorem price (z β e l h j : ℤ) :
    7*z-(e+l+2*h+4*j+6*β) =
    7*(z-e-l-h-2*j)+6*(e-β)+6*l+5*h+10*j := by
  linarith

theorem account (c d t r s A W β y e l h j z ε : ℤ) :
    58*(c+2*t)-102*d-6 =
    2*(c+3*t-A-W+3*β+y-2*d) +
    (s+e+l+2*h+4*j-4*r+2*A-2*y) +
    7*(2*c-s-z-2*d) + 6*(c+r+s-ε-1-2*d) +
    36*(c+3*t-2*d) + 2*(t-r) + 2*W + 6*ε +
    7*(z-e-l-h-2*j)+6*(e-β)+6*l+5*h+10*j := by
  linarith

theorem bound {α τ c d t r s A W β y e l h j z ε : ℤ}
    (cover : τ = c+2*t)
    (gain : e+l+h+2*j ≤ z)
    (small : 2*d ≤ c+3*t-A-W+3*β+y)
    (ports : 4*r-2*A+2*y ≤ s+e+l+2*h+4*j)
    (marks : 2*d ≤ 2*c-s-z)
    (paired : 2*d+1+ε ≤ c+r+s)
    (odd : 2*d ≤ c+3*t) (half : 2*d+1 ≤ α) :
    let H := t-r+W+3*ε+3*(e-β+l)+2*h+5*j
    0 ≤ h → 51*d+3+H ≤ 29*τ ∧ 109*d+32+H ≤ 29*(α+τ) ∧
    (2*d+2 ≤ α → 109*d+61+H ≤ 29*(α+τ)) := by
  dsimp
  intro hh
  constructor
  · linarith
  constructor
  · linarith
  intro he
  linarith

#print axioms boxes
#print axioms price
#print axioms account
#print axioms bound

end Charges
