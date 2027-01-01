import Mathlib.Tactic.Linarith

namespace Round36.Hub

-- The initial budget accounts for the centre, removed black vertices,
-- a root when white, and a possible hole outside that root.
theorem upper {n d a s t e : ℤ}
    (first : (a = 0 ∧ s ≥ 2) ∨ (a = 1 ∧ s ≥ 6))
    (extra : e = 0 ∨ e = 1)
    (size : n ≥ s + 9*t + 4*e) (cost : d ≤ a+t+e) :
    9*d ≤ n+8 := by
  omega

theorem five {n d : ℤ} (size : n ≥ 5) (upper : 9*d ≤ n+8) :
    5*d ≤ n := by
  omega

-- A,B count transfers through a branch towards and away from the centre.
-- J counts transfers across the centre. R,r count terminal black pegs.
theorem lower {k h A B J D U L R r : ℤ}
    (moves : h = k - R - r + J + 2*L + D)
    (centre : A ≤ B + J - r)
    (remote : k-1+R ≤ A+J)
    (back : B ≤ 1 + J + L - U - 2*r - 2*R)
    (initial : 1 ≤ D + U) :
    k-1+2*D+5*L ≤ 3*(h-k) := by
  omega

theorem exact {k d : ℤ}
    (lo : k-1 ≤ 3*d)
    (hi : d ≤ k / 3 + if k%3 = 2 then 1 else 0) :
    d = (k+1)/3 := by
  split at hi <;> omega

#print axioms upper
#print axioms five
#print axioms lower
#print axioms exact

end Round36.Hub
