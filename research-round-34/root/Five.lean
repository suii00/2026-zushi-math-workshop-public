import Mathlib.Tactic.Linarith

namespace Five

/-- q is the number of unmatched triangles.  j counts the extra guaranteed pegs. -/
theorem price {e l b j z : ℤ} (priced : z = 2*j+max b (e+l)) :
    2*(e+l)+6*j+16*b+30*j ≤ 18*z := by
  omega

theorem account (c d t r s a q b e l j z : ℤ) :
    146*(c+2*t)-256*d-16-2*q-30*j =
    4*(c+3*t-a-q+4*b-2*d) +
    (3*(t-r)+2*(s+e+l)+6*j-6*(r-a)-2*(a-q)) +
    (18*z-2*(e+l)-6*j-16*b-30*j) +
    18*(2*c-s-z-2*d) + 16*(c+r+s-1-2*d) +
    90*(c+3*t-2*d) + 7*(t-r) := by
  linarith

theorem bound {α τ c d t r s a q b e l j z : ℤ}
    (cover : τ = c+2*t) (gap : r ≤ t)
    (priced : z = 2*j+max b (e+l))
    (small : 2*d ≤ c+3*t-a-q+4*b)
    (ports : 6*(r-a)+2*(a-q) ≤ 3*(t-r)+2*(s+e+l)+6*j)
    (marks : 2*d ≤ 2*c-s-z)
    (paired : 2*d+1 ≤ c+r+s)
    (odd : 2*d ≤ c+3*t) (half : 2*d+1 ≤ α) :
    128*d+8+q+15*j ≤ 73*τ ∧ 274*d+81+q+15*j ≤ 73*(α+τ) ∧
    (2*d+2 ≤ α → 274*d+154+q+15*j ≤ 73*(α+τ)) := by
  have p := price priced
  have h : 128*d+8+q+15*j ≤ 73*τ := by linarith
  omega

#print axioms price
#print axioms account
#print axioms bound

end Five
