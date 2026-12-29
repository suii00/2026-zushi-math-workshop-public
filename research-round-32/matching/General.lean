import Mathlib.Tactic.Linarith

namespace GeneralCost

/-- A completed ordinary pair may be counted once. The number of bonuses
    and the remaining credit are common to both plays. -/
theorem combine_credit {K w b c w' b' c' use keep : ℤ}
    (left : K * b + w ≤ c) (right : K * b' + w' ≤ c')
    (consume : K * use + keep ≤ w + w') :
    K * (b + b' + use) + keep ≤ c + c' := by
  linarith

/-- In the pair case one of D,U suffices. The other words are tested
    separately, with the indicated values of C+L-U. -/
theorem end_play {d α w gD gU : ℤ}
    (playD : d ≤ α - gD) (playU : d ≤ α - gU - 1)
    (scores : -4 ≤ (w+4*(gD-α)) + (w+4*(gU-α))) :
    4*d ≤ w := by
  omega

theorem word {d α w g e : ℤ}
    (play : d ≤ α - g + e) (score : 4*e ≤ w+4*(g-α)) :
    4*d ≤ w := by
  omega

/-- K completed ordinary pairs buy two units of weight. -/
theorem ratio {α τ c t r d b K : ℤ}
    (kpos : 1 ≤ K) (cover : τ = c + 2*t)
    (ordinary : K*b ≤ c+r) (singles : r ≤ t)
    (proved : 4*d ≤ 2*(c+r) + 6*(t-r) + 4*r + 2*b)
    (half : 2*d+1 ≤ α) (matching : d+1 ≤ c) :
    (11*K+1)*d + 4*K ≤ (3*K+1)*(α+τ) := by
  have h1 := mul_le_mul_of_nonneg_left proved (by omega : 0 ≤ K)
  have h2 := mul_le_mul_of_nonneg_left matching (by omega : 0 ≤ K-1)
  have h3 := mul_le_mul_of_nonneg_left half (by omega : 0 ≤ 3*K+1)
  have h4 := congrArg (fun a => (3*K+1)*a) cover
  linarith

theorem six {α τ c t r d b : ℤ}
    (cover : τ = c + 2*t) (ordinary : 6*b ≤ c+r) (singles : r ≤ t)
    (proved : 4*d ≤ 2*(c+r) + 6*(t-r) + 4*r + 2*b)
    (half : 2*d+1 ≤ α) (matching : d+1 ≤ c) :
    12*d ≤ 7*c + 18*t + r ∧
    24*d + 5*c ≤ 19*τ ∧ 67*d + 24 ≤ 19*(α+τ) ∧
    (2*d+2 ≤ α → 67*d + 43 ≤ 19*(α+τ)) := by
  omega

theorem twelve {α τ c t r d b : ℤ}
    (cover : τ = c + 2*t) (ordinary : 12*b ≤ c+r) (singles : r ≤ t)
    (proved : 4*d ≤ 2*(c+r) + 6*(t-r) + 4*r + 2*b)
    (half : 2*d+1 ≤ α) (matching : d+1 ≤ c) :
    24*d ≤ 13*c + 36*t + r ∧
    48*d + 11*c ≤ 37*τ ∧ 133*d + 48 ≤ 37*(α+τ) ∧
    (2*d+2 ≤ α → 133*d + 85 ≤ 37*(α+τ)) := by
  omega

/-- No credit at any size. F and G are the D and best U endpoints. -/
theorem odd {α τ c t r u d F G : ℤ}
    (cover : τ = c + 2*t) (indep : α = c+u)
    (scores : -4 ≤ 2*(2*(c+r)+6*(t-r)+4*r)+4*(F+G-2*α))
    (playD : d ≤ α-F) (playU : d ≤ α-G-1)
    (half : 2*d+1 ≤ α) (matching : d+1 ≤ c) :
    α+u-1-3*t ≤ F+G ∧ 2*d ≤ c+3*t ∧ 5*d+1 ≤ 3*τ ∧
    11*d+4 ≤ 3*(α+τ) ∧ (2*d+2 ≤ α → 11*d+7 ≤ 3*(α+τ)) := by
  omega

#print axioms odd
#print axioms twelve
#print axioms combine_credit
#print axioms end_play
#print axioms word
#print axioms ratio
#print axioms six
end GeneralCost
