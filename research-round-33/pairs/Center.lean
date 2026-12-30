import Mathlib.Tactic.Linarith

namespace Center

/-- F and M dominate the two protected peg counts g and h. -/
theorem scores {α c u s r j F M g h d : ℤ}
    (playD : d ≤ α-F) (playU : d ≤ α-1-M)
    (restoreD : g ≤ F) (restoreU : h ≤ M)
    (indep : α = c+u) (residual : c+r = s+j)
    (sum : -4 ≤ (4*(g-u)-2*s) + (4*(h-u)-2*s)) :
    2*u+s-1 ≤ F+M ∧ 2*d ≤ 2*c-s ∧
    (j ≤ 2*r → α+(u-r)-1 ≤ F+M) := by
  omega

theorem bound {α τ d c t r s j : ℤ}
    (cover : τ = c+2*t) (gap : r ≤ t) (residual : c+r = s+j)
    (center : 2*d ≤ 2*c-s)
    (leaves : 2*d ≤ c+r+2*s-1)
    (odd : 2*d ≤ c+3*t) (half : 2*d+1 ≤ α) :
    12*d+1 ≤ 7*τ ∧ 26*d+8 ≤ 7*(α+τ) ∧
    (2*d+2 ≤ α → 26*d+15 ≤ 7*(α+τ)) ∧
    (j ≤ 2*t+r → 2*d ≤ τ) := by
  omega

theorem gap_sum (α c r t d s : ℤ) :
    14*(α+c+2*t)-52*d-15 =
    2*(2*c-s-2*d)+(c+r+2*s-1-2*d)+(t-r)+9*(c+3*t-2*d)+14*(α-2*d-1) := by
  omega

#print axioms gap_sum
#print axioms scores
#print axioms bound
end Center
