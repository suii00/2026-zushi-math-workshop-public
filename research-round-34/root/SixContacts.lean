import Mathlib.Tactic.Linarith

namespace SixContacts

def loss (W β e l h j ε : ℤ) : ℤ :=
  6*W+12*ε+12*(e-β)+8*l+8*h+16*j

theorem account (c d t r s A W β e l h j ε : ℤ) :
    120*(c+2*t)-212*d-12 =
    6*(c+3*t-A-W+2*β-2*d) +
    (2*s+2*e+6*l+6*h+12*j-12*r+6*A) +
    14*(2*c-s-e-l-h-2*j-2*d) + 12*(c+r+s-ε-1-2*d) +
    74*(c+3*t-2*d) + loss W β e l h j ε := by
  unfold loss
  linarith

theorem bound {α τ c d t r s A W β e l h j ε : ℤ}
    (cover : τ = c+2*t)
    (small : 2*d ≤ c+3*t-A-W+2*β)
    (ports : 12*r-6*A ≤ 2*s+2*e+6*l+6*h+12*j)
    (marks : 2*d ≤ 2*c-s-e-l-h-2*j)
    (paired : 2*d+1+ε ≤ c+r+s)
    (odd : 2*d ≤ c+3*t) (half : 2*d+1 ≤ α)
    (parent : β ≤ e)
    (hw : 0 ≤ W) (hl : 0 ≤ l) (hh : 0 ≤ h) (hj : 0 ≤ j) (he : 0 ≤ ε) :
    0 ≤ loss W β e l h j ε ∧
    212*d+12+loss W β e l h j ε ≤ 120*τ ∧
    53*d+3 ≤ 30*τ ∧ 113*d+33 ≤ 30*(α+τ) ∧
    (2*d+2 ≤ α → 113*d+63 ≤ 30*(α+τ)) := by
  have a := account c d t r s A W β e l h j ε
  have b : 0 ≤ loss W β e l h j ε := by
    unfold loss
    linarith
  have x : 212*d+12+loss W β e l h j ε ≤ 120*τ := by linarith
  have bt : 212*d+12 ≤ 120*τ := by linarith
  have z : 53*d+3 ≤ 30*τ := by omega
  refine ⟨b, x, z, ?_, ?_⟩
  · omega
  intro hhalf
  omega

#print axioms account
#print axioms bound

end SixContacts
