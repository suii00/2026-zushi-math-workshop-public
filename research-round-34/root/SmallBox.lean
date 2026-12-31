import Mathlib.Tactic.Linarith

namespace SmallBox

/-- A score inequality and the matching counts after removal of the small components. -/
theorem reduction {n α ν t c a b k m p q r h w g l F M d : ℤ}
    (num : m = n-2*k-a) (rank : p+q = ν-k)
    (pairs : m-h = p+2*q+r) (weight : w = 2*p+6*q+4*r)
    (gap : t = n-α-ν) (ordinary : c = ν-t)
    (targets : α ≤ h+k+b) (size : k ≤ 2*a)
    (score : -4 ≤ (w+2*a+4*(g-h-a)) + (w+2*a+4*(l-h-a)))
    (first : g ≤ F) (both : l ≤ M)
    (playD : d ≤ α-F) (playU : d ≤ α-1-M) :
    2*d ≤ c+3*t+k-3*a+4*b ∧ 2*d ≤ c+3*t-a+4*b := by
  constructor <;> linarith

/-- Count the small components using the number of exits and the reserve. -/
theorem count {t r s a b e j z : ℤ}
    (ports : 2*(r-a) ≤ t-r+2*j+s+e)
    (bonus : z = 2*j+max b e) (nonneg : 0 ≤ j) :
    3*r-t-s-z ≤ 2*a ∧ b ≤ z := by
  omega

/-- The graph estimates are hypotheses. The conclusion only uses linear arithmetic. -/
theorem bound {α τ c d t r s a b z : ℤ}
    (cover : τ = c+2*t) (gap : r ≤ t)
    (small : 2*d ≤ c+3*t-a+4*b)
    (counted : 3*r-t-s-z ≤ 2*a) (matched : b ≤ z)
    (arms : 2*d ≤ 2*c-s-z)
    (leaves : 2*d ≤ c+r+2*s-1)
    (odd : 2*d ≤ c+3*t) (half : 2*d+1 ≤ α) :
    55*d+2 ≤ 32*τ ∧ 119*d+34 ≤ 32*(α+τ) ∧
    (2*d+2 ≤ α → 119*d+66 ≤ 32*(α+τ)) := by
  have step : 4*d ≤ 2*c+7*t-3*r+s+9*z := by linarith
  have added : 30*d ≤ 24*c+8*t-4 := by linarith
  have total : 55*d+2 ≤ 32*τ := by linarith
  omega

#print axioms reduction
#print axioms count
#print axioms bound

end SmallBox
