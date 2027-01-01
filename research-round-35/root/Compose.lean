import Mathlib.Tactic.Linarith

namespace Round35

-- The three estimates may come from different pairs of plays.
theorem merge {c t z s r A K W β e p ε G q : ℤ}
    (small : z + A + W ≤ c + 3*t + 2*β)
    (ports : z + s + e + r + q ≤ 2*c + K)
    (old : z + 1 + ε ≤ c + r + s)
    (added : z + 1 + G ≤ c + r + s)
    (cliques : 2*K ≤ A) (loss : 0 ≤ W) (parents : β+p ≤ e) :
    5*z + 2 + 2*(p + q + max ε G) ≤ 7*(c+2*t) - 11*t := by
  have h : z + 1 + max ε G ≤ c + r + s := by
    rcases le_total ε G with h | h
    · rw [max_eq_right h]
      exact added
    · rw [max_eq_left h]
      exact old
  linarith

theorem slope {d τ t α z δ H : ℤ}
    (first : 2*d ≤ z) (odd : z ≤ τ + t)
    (paired : z + 1 + δ ≤ α) (both : 5*z + 2 + 2*H ≤ 7*τ - 11*t) :
    16*d + 1 + H ≤ 9*τ ∧ 34*d + 10 + H + 9*δ ≤ 9*(α+τ) := by
  constructor <;> linarith

-- u/v is a hypothetical coefficient. v is positive and u is nonnegative.
theorem conditional {d τ t α δ H u v : ℤ}
    (hu : 0 ≤ u) (hv : 0 < v)
    (target : 2*v*d ≤ v*τ + u*t)
    (paired : 2*d + 1 + δ ≤ α) (both : 10*d + 2 + 2*H ≤ 7*τ - 11*t) :
    (44*v+24*u)*d + 11*v+9*u + (11*v+7*u)*δ + 2*u*H ≤ (11*v+7*u)*(α+τ) := by
  have h : 0 ≤ 11*v+7*u := by linarith
  linarith only [target, mul_le_mul_of_nonneg_left both hu,
    mul_le_mul_of_nonneg_left paired h]

theorem half {d τ t α δ H : ℤ}
    (target : 4*d ≤ 2*τ + t)
    (paired : 2*d + 1 + δ ≤ α) (both : 10*d + 2 + 2*H ≤ 7*τ - 11*t) :
    112*d + 31 + 29*δ + 2*H ≤ 29*(α+τ) := by
  have h := conditional (u := 1) (v := 2) (by decide) (by decide)
    (by linarith : 2*2*d ≤ 2*τ + 1*t) paired both
  linarith

#print axioms merge
#print axioms slope
#print axioms conditional
#print axioms half

end Round35
