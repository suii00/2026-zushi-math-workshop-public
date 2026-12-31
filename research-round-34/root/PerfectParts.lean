import Mathlib.Tactic.Linarith

namespace PerfectParts

-- z = 2α - 1 - F - M. p counts components of G - T - S with a perfect matching.
def loss (A K W β e ε p : ℤ) : ℤ :=
  A-2*K+W+2*(e-β-p)+2*ε

theorem account (c t z s r A K W β e ε p : ℤ) :
    7*c+3*t-5*z-2-2*p =
    (c+3*t-A-W+2*β-z) + 2*(2*c-s-e-r+K-z) +
    2*(c+r+s-1-ε-z) + loss A K W β e ε p := by
  unfold loss
  linarith

theorem bound {α τ c d t z s r A K W β e ε p : ℤ}
    (cover : τ = c+2*t) (cost : 2*d ≤ z)
    (small : z ≤ c+3*t-A-W+2*β) (free : 2*K ≤ A) (parent : β+p ≤ e)
    (marks : z ≤ 2*c-s-e-r+K) (paired : z+1+ε ≤ c+r+s)
    (odd : z ≤ c+3*t) (half : z+1 ≤ α)
    (hw : 0 ≤ W) (he : 0 ≤ ε) :
    0 ≤ loss A K W β e ε p ∧
    5*z+2+2*p+loss A K W β e ε p ≤ 7*c+3*t ∧
    8*z+1+p ≤ 9*τ ∧ 17*z+10+p ≤ 9*(α+τ) ∧
    16*d+1+p ≤ 9*τ ∧ 34*d+10+p ≤ 9*(α+τ) ∧
    (2*d+2 ≤ α → 34*d+19+p ≤ 9*(α+τ)) := by
  have a := account c t z s r A K W β e ε p
  have b : 0 ≤ loss A K W β e ε p := by
    unfold loss
    linarith
  have u : 5*z+2+2*p+loss A K W β e ε p ≤ 7*c+3*t := by linarith
  have v : 8*z+1+p ≤ 9*τ := by linarith
  refine ⟨b, u, v, ?_, ?_, ?_, fun h => ?_⟩ <;> linarith

#print axioms account
#print axioms bound

end PerfectParts
