import Mathlib.Tactic.Linarith

namespace Barrier

/-- In each play, the score before clearing collisions counts pegs
    in T, plus one for each of the r reserved triples. -/
theorem surplus {F M g h u s b α c d : ℤ}
    (tracked : 4*b ≤ s)
    (credit : -4 ≤ (4*(g-u)-2*s+2*b) + (4*(h-u)-2*s+2*b))
    (restoreD : g ≤ F) (restoreU : h ≤ M)
    (indep : α = c+u) (playD : d ≤ α-F) (playU : d ≤ α-M-1) :
    2*u+s-s/4-1 ≤ F+M ∧ 2*d ≤ 2*c-s+s/4 ∧ 8*d ≤ 8*c-3*s := by
  omega

/-- Combine the three cover-side estimates and the independence bound. -/
theorem bound {d α τ c r t s : ℤ}
    (cover : τ = c+2*t) (gap : r ≤ t)
    (critical : 8*d ≤ 8*c-3*s)
    (leaves : 2*d ≤ c+r+2*s-1)
    (odd : 2*d ≤ c+3*t) (half : 2*d+1 ≤ α) :
    46*d+2 ≤ 27*τ ∧ 100*d+29 ≤ 27*(α+τ) ∧
    (2*d+2 ≤ α → 100*d+56 ≤ 27*(α+τ)) := by
  have aux : 92*d+3 ≤ 54*τ := by linarith
  omega

#print axioms surplus
#print axioms bound
end Barrier
