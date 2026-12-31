import Mathlib.Tactic.Linarith

namespace FiveContacts

def loss (W β e l h j ε : ℤ) : ℤ :=
  5*W+10*ε+10*(e-β)+8*l+7*h+14*j

theorem account (c d t r s A W β e l h j ε : ℤ) :
    102*(c+2*t)-180*d-10 =
    5*(c+3*t-A-W+2*β-2*d) +
    (2*s+2*e+4*l+5*h+10*j-10*r+5*A) +
    12*(2*c-s-e-l-h-2*j-2*d) + 10*(c+r+s-ε-1-2*d) +
    63*(c+3*t-2*d) + loss W β e l h j ε := by
  unfold loss
  linarith

theorem bound {α τ c d t r s A W β e l h j ε : ℤ}
    (cover : τ = c+2*t)
    (small : 2*d ≤ c+3*t-A-W+2*β)
    (ports : 10*r-5*A ≤ 2*s+2*e+4*l+5*h+10*j)
    (marks : 2*d ≤ 2*c-s-e-l-h-2*j)
    (paired : 2*d+1+ε ≤ c+r+s)
    (odd : 2*d ≤ c+3*t) (half : 2*d+1 ≤ α)
    (parent : β ≤ e)
    (hw : 0 ≤ W) (hl : 0 ≤ l) (hh : 0 ≤ h) (hj : 0 ≤ j) (he : 0 ≤ ε) :
    0 ≤ loss W β e l h j ε ∧
    180*d+10+loss W β e l h j ε ≤ 102*τ ∧
    90*d+5 ≤ 51*τ ∧ 64*d+19 ≤ 17*(α+τ) ∧
    (2*d+2 ≤ α → 64*d+36 ≤ 17*(α+τ)) := by
  have a := account c d t r s A W β e l h j ε
  have b : 0 ≤ loss W β e l h j ε := by
    unfold loss
    linarith
  have x : 180*d+10+loss W β e l h j ε ≤ 102*τ := by linarith
  have bt : 180*d+10 ≤ 102*τ := by linarith
  have z : 90*d+5 ≤ 51*τ := by omega
  refine ⟨b, x, z, ?_, ?_⟩
  · omega
  intro hhalf
  omega

#print axioms account
#print axioms bound

end FiveContacts
