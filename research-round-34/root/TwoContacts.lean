import Mathlib.Tactic.Linarith

namespace TwoContacts

theorem price {e l h b j z : ℤ} (priced : z = 2*j+max b (e+l+h)) :
    2*(e+l)+3*h+6*j+12*b+24*j+e+l ≤ 15*z := by
  omega

theorem account (c d t r s a q b e l h j z : ℤ) :
    122*(c+2*t)-214*d-13-24*j-e-l =
    3*(c+3*t-a-q+4*b-2*d) +
    (3*(t-r)+2*(s+e+l)+3*h+6*j-6*(r-a)-3*(a-q)) +
    (15*z-2*(e+l)-3*h-6*j-12*b-24*j-e-l) +
    15*(2*c-s-z-2*d) + 13*(c+r+s-1-2*d) +
    76*(c+3*t-2*d) + 4*(t-r) := by
  linarith

theorem bound {α τ c d t r s a q b e l h j z : ℤ}
    (cover : τ = c+2*t) (gap : r ≤ t)
    (priced : z = 2*j+max b (e+l+h)) (ee : 0 ≤ e) (ll : 0 ≤ l)
    (small : 2*d ≤ c+3*t-a-q+4*b)
    (ports : 6*(r-a)+3*(a-q) ≤ 3*(t-r)+2*(s+e+l)+3*h+6*j)
    (marks : 2*d ≤ 2*c-s-z)
    (paired : 2*d+1 ≤ c+r+s)
    (odd : 2*d ≤ c+3*t) (half : 2*d+1 ≤ α) :
    107*d+7+12*j ≤ 61*τ ∧ 229*d+68+12*j ≤ 61*(α+τ) ∧
    (2*d+2 ≤ α → 229*d+129+12*j ≤ 61*(α+τ)) := by
  have p := price priced
  have m : 214*d+13+24*j+e+l ≤ 122*τ := by linarith
  omega

#print axioms price
#print axioms account
#print axioms bound

end TwoContacts
