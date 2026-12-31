import Mathlib.Tactic.Linarith

namespace Exchange

/-- An entering edge at a large component consumes a place that is already
    available at its root. One exchange pays for up to three of these edges. -/
theorem price {e l h b j z u k : ℤ} (gain : e+l+h+2*j ≤ z) :
    2*(e-b+l)+b+u+3*h+6*j+12*b-3*k+
    20*j+11*(e-b)+11*l+10*h+(3*k-u) ≤ 13*z := by
  linarith

theorem account (c d t r s a q b e l h j z u k : ℤ) :
    106*(c+2*t)-186*d-11 =
    3*(c+3*t-a-q+4*b-k-2*d) +
    (3*(t-r)+2*(s+e-b+l)+b+u+3*h+6*j-6*(r-a)-3*(a-q)) +
    (13*z-2*(e-b+l)-b-u-3*h-6*j-12*b+3*k) +
    13*(2*c-s-z-2*d) + 11*(c+r+s-1-2*d) +
    66*(c+3*t-2*d) + 2*(t-r) := by
  linarith

theorem bound {α τ c d t r s a q b e l h j z u k : ℤ}
    (cover : τ = c+2*t) (gap : r ≤ t)
    (gain : e+l+h+2*j ≤ z) (three : u ≤ 3*k)
    (reach : b ≤ e) (ll : 0 ≤ l) (hh : 0 ≤ h)
    (small : 2*d ≤ c+3*t-a-q+4*b-k)
    (ports : 6*(r-a)+3*(a-q) ≤ 3*(t-r)+2*(s+e-b+l)+b+u+3*h+6*j)
    (marks : 2*d ≤ 2*c-s-z)
    (paired : 2*d+1 ≤ c+r+s)
    (odd : 2*d ≤ c+3*t) (half : 2*d+1 ≤ α) :
    93*d+6+10*j ≤ 53*τ ∧ 199*d+59+10*j ≤ 53*(α+τ) ∧
    (2*d+2 ≤ α → 199*d+112+10*j ≤ 53*(α+τ)) := by
  have p := price (u:=u) (k:=k) (b:=b) gain
  have m : 186*d+11+20*j ≤ 106*τ := by linarith
  omega

#print axioms price
#print axioms account
#print axioms bound

end Exchange
