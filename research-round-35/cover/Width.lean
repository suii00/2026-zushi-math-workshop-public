import Mathlib.Tactic.Linarith
namespace Round35.Threshold

-- h counts the special pairs. An offending root has w = 2*d-τ > 0.
theorem width {d τ z t r h c s e K ε w : ℤ}
    (loss : w = 2*d-τ) (games : 2*d ≤ z)
    (gap : h = t-r) (ordinary : c = τ-2*t)
    (forward : z+s+e+2*(r-K) ≤ 2*c)
    (neighborhood : z+1+ε ≤ c+r+s) :
    6*h+5*r+1+2*w+e+ε+2*(r-K) ≤ τ ∧
    2*h+r+w+1+ε ≤ s ∧ s+4*h+4*r+w+e+2*(r-K) ≤ τ := by
  constructor
  · linarith
  constructor <;> linarith

-- If r=0 and h>0, G-T-S has a component with a perfect matching.
theorem threshold {τ h d w r K e ε : ℤ}
    (bad : 0 < w) (loss : w = 2*d-τ)
    (nonneg : 0 ≤ K) (free : K ≤ r) (entry : 0 ≤ e)
    (excess : 0 ≤ ε) (perfect : r = 0 → 1 ≤ e)
    (size : 6*h+5*r+1+2*w+e+ε+2*(r-K) ≤ τ) :
    6*h+5 ≤ τ ∧ (1 ≤ r → 6*h+9 ≤ τ) ∧
    (w = 1 ∨ 6*h+6 ≤ τ) := by
  omega

-- k is the last settled value of h.
theorem propagation {d τ h k : ℤ}
    (previous : h ≤ k → 2*d ≤ τ)
    (next : τ < 2*d → 6*h+5 ≤ τ)
    (small : τ ≤ 6*k+10) : 2*d ≤ τ := by
  omega

-- In the first possible cover size the two bounds on s differ by one.
theorem first {d τ h k w r K e s ε z : ℤ}
    (bad : τ < 2*d) (odd : 2*d ≤ z)
    (gap : k < h) (firstSize : τ = 6*k+11)
    (loss : w = 2*d-τ) (nonneg : 0 ≤ K) (free : K ≤ r)
    (entry : 0 ≤ e) (excess : 0 ≤ ε) (perfect : r = 0 → 1 ≤ e)
    (fwd : z+s+e+2*(r-K) ≤ 2*(τ-2*(h+r)))
    (old : z+1+ε ≤ τ-2*(h+r)+r+s) :
    h = k+1 ∧ r = 0 ∧ w = 1 ∧ z = 2*d ∧
    2*h+2+ε ≤ s ∧ s+e ≤ 2*h+4 ∧ e+ε ≤ 2 := by
  omega

theorem size {d τ h n α : ℤ}
    (bad : τ < 2*d) (width : 6*h+5 ≤ τ)
    (order : n = α+τ) (paired : 2*d+2 ≤ α) :
    12*h+13 ≤ n := by
  omega

theorem residual {h τ ν r s c i l : ℤ}
    (top : τ = 6*h+5) (exact : r = 0) (gap : h = τ-ν-r)
    (ordinary : c = 2*ν-τ) (cover : 2*h+2 ≤ s) (upper : s ≤ 2*h+3)
    (order : l = 2*ν+r-2*s) (indep : i = c+r-s) :
    (s = 2*h+2 ∧ l = 6*h+6 ∧ i = 2*h+3) ∨
    (s = 2*h+3 ∧ l = 6*h+4 ∧ i = 2*h+2) := by
  omega

theorem noSlack {F M α z d : ℤ}
    (one : d ≤ α-F) (two : d ≤ α-1-M)
    (loss : z = 2*α-1-F-M) (opt : z = 2*d) :
    F = α-d ∧ M = α-1-d := by
  omega

#print axioms width
#print axioms threshold
#print axioms propagation
#print axioms first
#print axioms size
#print axioms residual
#print axioms noSlack

end Round35.Threshold
