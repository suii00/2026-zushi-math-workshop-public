import Mathlib.Tactic.Linarith

namespace Round35.Four

-- q counts the black-black pairs, k the white vertices on the odd cycles.
theorem cover {α τ ν q r k w F M z d : ℤ}
    (gap : τ = ν+q+r) (mass : w = 2*(ν-q-k)+4*q+2*k+2*r)
    (score : -4 ≤ 2*w+4*(F+M-2*α))
    (games : z = 2*α-1-F-M)
    (firstD : d ≤ α-F) (firstU : d ≤ α-1-M) :
    2*d ≤ z ∧ z ≤ τ := by
  constructor <;> linarith

theorem both {α τ F M z d e : ℤ}
    (games : z = 2*α-1-F-M) (bound : z ≤ τ)
    (firstD : d ≤ α-F) (firstU : d ≤ α-1-M)
    (instead : e ≤ α+1-F) (noD : e ≤ α-1-M) :
    2*d ≤ τ ∧ 2*e ≤ τ+1 ∧
    (2*d = τ → F = α-d ∧ M = α-1-d ∧ e ≤ d) ∧
    (2*e = τ+1 → F = α+1-e ∧ M = α-1-e ∧ d ≤ e-1) := by
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · intro h
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro h
    exact ⟨by linarith, by linarith, by linarith⟩

-- Four copies suffice for the projection through a subdivided edge.
theorem avoid {d τ m b s : ℤ}
    (loss : d = m-τ)
    (projection : 4*m+2*s ≤ b)
    (applied : 2*b ≤ 3*(4*τ+1)) :
    2*d+s ≤ τ := by
  by_contra! h
  have : τ+1 ≤ 2*d+s := h
  linarith

theorem width {n α τ d z δ s : ℤ}
    (size : n = τ+α) (bounded : z ≤ τ)
    (paired : z+1+δ ≤ α) (cost : 2*d+s ≤ τ) (games : 2*d ≤ z) :
    2*z+1+δ ≤ n ∧ 4*d+s+1+δ ≤ n := by
  constructor <;> linarith

#print axioms cover
#print axioms both
#print axioms avoid
#print axioms width

end Round35.Four
