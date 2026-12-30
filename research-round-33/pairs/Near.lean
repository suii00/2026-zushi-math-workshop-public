import Mathlib.Tactic.Linarith

namespace Near

theorem gap (α c t r s d : ℤ) :
    54*(α+c+2*t)-200*d-57 =
      2*(8*c-3*s-8*d)+3*(c+r+2*s-1-2*d)+3*(t-r)
      +35*(c+3*t-2*d)+54*(α-2*d-1) := by
  omega

theorem ratios {α c t r s d b z a o k : ℚ}
    (h1 : b = 8*c-3*s-8*d) (h2 : z = c+r+2*s-2*d)
    (h3 : a = t-r) (h4 : o = c+3*t-2*d) (h5 : k = α-2*d) :
    54*t = 16*d + 19*o - 2*b - 3*z - 3*a ∧
    c = 2*d-3*t+o ∧ s = (8*c-8*d-b)/3 ∧
    r = t-a ∧ α = 2*d+k := by
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

#print axioms gap
#print axioms ratios
end Near
