import Mathlib.Tactic.Linarith

namespace MatchingDeficiency

/-- (4) implies both bounds in (3). Each full-hole odd component not
    touched by a crossing matching edge forces an uncovered hole. -/
theorem hole_bound {f u q k h nh ah : ℤ}
    (retained : u - (q-k) ≤ f)
    (matching : q-k ≤ h - 2*nh) (ind : q ≤ ah) (one : 1 ≤ ah)
    (contact : q = 0 ∨ 1 ≤ k) (nonneg : 0 ≤ k) :
    u - min (h - 2*nh) (ah-1) ≤ f := by
  omega

/-- Fill a specified hole or a pair into the numerical estimate. -/
theorem starts {f u h nh ah : ℤ} (b : u - min (h - 2*nh) (ah-1) ≤ f)
    (initial : ah = 1 ∨ h = 2*nh) : u ≤ f := by
  omega

/-- Removing both ends of a root edge and then using ordinary jumps. -/
theorem root_bound {m n f ν τ : ℤ}
    (pair : n - 2*ν ≤ f) (play : m ≤ n - f - 1) :
    m - τ + 1 ≤ 2*ν - τ := by
  omega

/-- The third summand is the improvement from the matching theorem. -/
theorem slack (α τ d a : ℤ) :
    1204*(α+τ) - 4215*d - 1602 =
    1204*(α - 2*d - 1) + (1204*τ - 1806*d - a - 397) + (a - d - 1) := by
  omega

theorem bound {α τ d a : ℤ}
    (paired : 2*d + 1 ≤ α) (charged : 1806*d + a + 397 ≤ 1204*τ)
    (matched : d + 1 ≤ a) :
    1807*d + 398 ≤ 1204*τ ∧ 4215*d + 1602 ≤ 1204*(α+τ) := by
  omega

theorem other_roots {α τ d a : ℤ}
    (strict : 2*d + 2 ≤ α) (charged : 1806*d + a + 397 ≤ 1204*τ)
    (matched : d + 1 ≤ a) : 4215*d + 2806 ≤ 1204*(α+τ) := by
  omega

#print axioms hole_bound
#print axioms starts
#print axioms root_bound
#print axioms slack
#print axioms bound
#print axioms other_roots
end MatchingDeficiency
