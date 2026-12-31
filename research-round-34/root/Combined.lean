import Mathlib.Tactic.Linarith

namespace Combined

/-- Holding the same b fixed in the two bounds saves one unit of z. -/
theorem price {b e l j z : ℤ}
    (priced : z = 2*j+max b (e+l)) :
    2*(e+l)+6*j+24*b+46*j ≤ 26*z := by
  omega

/-- An identity of slacks. The graph inequalities themselves are not assumed here. -/
theorem account (c d t r s a b e l j z : ℤ) :
    210*(c+2*t)-368*d-24 =
    6*(c+3*t-a+4*b-2*d) +
    (3*(t-r)+2*(s+e+l)+6*j-6*(r-a)) +
    (26*z-2*(e+l)-6*j-24*b) +
    26*(2*c-s-z-2*d) + 24*(c+r+s-1-2*d) +
    128*(c+3*t-2*d) + 15*(t-r) := by
  linarith

theorem bound {α τ c d t r s a b e l j z : ℤ}
    (cover : τ = c+2*t) (gap : r ≤ t)
    (priced : z = 2*j+max b (e+l))
    (small : 2*d ≤ c+3*t-a+4*b)
    (ports : 6*(r-a) ≤ 3*(t-r)+2*(s+e+l)+6*j)
    (marks : 2*d ≤ 2*c-s-z)
    (paired : 2*d+1 ≤ c+r+s)
    (odd : 2*d ≤ c+3*t) (half : 2*d+1 ≤ α) :
    184*d+12+23*j ≤ 105*τ ∧ 394*d+117+23*j ≤ 105*(α+τ) ∧
    (2*d+2 ≤ α → 394*d+222+23*j ≤ 105*(α+τ)) := by
  have p := price priced
  have h : 184*d+12+23*j ≤ 105*τ := by linarith
  omega

#print axioms price
#print axioms account
#print axioms bound

end Combined
