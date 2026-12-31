import Mathlib.Tactic.Linarith

namespace Port

/-- Two units for each free box, four for an attached box including its
    parent, reduced to two for each of f special five-vertex boxes. -/
theorem reduction {n α ν c t a β f k ρ p j r h w x₁ x₂ F M d : ℤ}
    (pairs : p + j = ν - k - β)
    (outside : n-2*k-a-β-h = p+2*j+r-a+β)
    (weight : w = 2*p+6*j+4*(r-a)+2*a+4*β-2*f)
    (gap : t = n-α-ν) (ordinary : c = ν-t)
    (targets : 4*(α-h-β) ≤ ρ+3*k)
    (score : -4 ≤ (w+4*(x₁-h-a-β)) + (w+4*(x₂-h-a-β)))
    (first : x₁ ≤ F) (both : x₂ ≤ M)
    (playD : d ≤ α-F) (playU : d ≤ α-1-M) :
    2*d ≤ c+3*t-3*a+ρ+β-f := by
  linarith

/-- Split ρ into free, discounted, and remaining matched components.
    The first summand in the slack accounts for tiny independence numbers. -/
theorem cost (c d t a β f ρ A W y : ℤ)
    (sum : ρ = 3*a - A - W + β + f + y)
    (play : 2*d ≤ c+3*t-3*a+ρ+β-f) :
    2*d ≤ c+3*t-A-W+2*β+y := by
  linarith

def loss (W β e l h j z ε : ℤ) : ℤ :=
  2*W+4*ε+5*(z-e-l-h-2*j)+4*(e-β+l)+3*h+6*j

theorem account (c d t r s A W β y e l h j z ε : ℤ) :
    42*(c+2*t)-74*d-4 =
    2*(c+3*t-A-W+2*β+y-2*d) +
    (s+e+l+2*h+4*j-4*r+2*A-2*y) +
    5*(2*c-s-z-2*d) + 4*(c+r+s-ε-1-2*d) +
    26*(c+3*t-2*d) + loss W β e l h j z ε := by
  unfold loss
  linarith

theorem bound {α τ c d t r s A W β y e l h j z ε : ℤ}
    (cover : τ = c+2*t)
    (small : 2*d ≤ c+3*t-A-W+2*β+y)
    (ports : 4*r-2*A+2*y ≤ s+e+l+2*h+4*j)
    (marks : 2*d ≤ 2*c-s-z)
    (paired : 2*d+1+ε ≤ c+r+s)
    (odd : 2*d ≤ c+3*t) (half : 2*d+1 ≤ α)
    (gain : e+l+h+2*j ≤ z) (parent : β ≤ e)
    (hw : 0 ≤ W) (hl : 0 ≤ l) (hh : 0 ≤ h) (hj : 0 ≤ j) (he : 0 ≤ ε) :
    0 ≤ loss W β e l h j z ε ∧
    74*d+4+loss W β e l h j z ε ≤ 42*τ ∧
    37*d+2 ≤ 21*τ ∧ 79*d+23 ≤ 21*(α+τ) ∧
    (2*d+2 ≤ α → 79*d+44 ≤ 21*(α+τ)) := by
  have a := account c d t r s A W β y e l h j z ε
  have b : 0 ≤ loss W β e l h j z ε := by
    unfold loss
    linarith
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  intro hhalf
  linarith

#print axioms reduction
#print axioms cost
#print axioms account
#print axioms bound

end Port
