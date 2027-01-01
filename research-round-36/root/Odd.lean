import Mathlib.Tactic.Linarith

namespace Round36.Odd

-- A = a + 1 and B are the two independence numbers. U,V are the
-- two-hole maxima on the arms, M is the two-hole maximum at the leaf.
theorem contacts {a b A B F U H V M : ℤ}
    (thin : A = a + 1) (even : (a + b) % 2 = 0)
    (limit : 2*M ≤ 2*(1+A+B) - (a+b+2))
    (one : 1+F+V ≤ M) (two : 1+U+H ≤ M)
    (right : 2*B-1-b ≤ H+V)
    (hole : A ≤ 2*F) (edge : A-1 ≤ 2*U) :
    F = A - (a+1)/2 ∧ U = A - 1 - a/2 ∧
    H = B - (b+1)/2 ∧ V = B - 1 - b/2 := by
  omega

-- λ is the global surplus and s counts isolated vertices after
-- removing the root and its neighbour.
theorem oneComponent {surplus s τ A a : ℤ}
    (large : τ ≥ 14) (size : a = τ - 1)
    (split : surplus = s + (A - a))
    (oddExclusion : a ≥ 13 → A - a ≤ 3 → False) :
    surplus ≥ s + 4 := by
  by_contra h
  exact oddExclusion (by omega) (by omega)

theorem remainder {n τ α d : ℤ}
    (large : n ≥ 16) (order : n = τ+α) (gap : n = 4*d+3)
    (black : 2*d ≤ τ) (white : 2*d+2 ≤ α)
    (small : n ≤ 27 → 5*d ≤ n)
    (newBound : τ ≥ 14 → 2*d = τ → 4*d+4 ≤ n) :
    n ≥ 31 ∧ τ = 2*d+1 ∧ α = 2*d+2 := by
  omega

#print axioms contacts
#print axioms oneComponent
#print axioms remainder

end Round36.Odd
