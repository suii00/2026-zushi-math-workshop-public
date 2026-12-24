import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

namespace Refold

/-- Squared norm in a triangular lattice, in units of its edge squared. -/
def eisenstein (m n : ℤ) := m^2 + m*n + n^2

theorem norm_pos (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) : 0 < eisenstein m n := by
  unfold eisenstein
  rcases h with hm|hn
  · nlinarith [sq_pos_of_ne_zero hm, sq_nonneg n, sq_nonneg (m+n)]
  · nlinarith [sq_pos_of_ne_zero hn, sq_nonneg m, sq_nonneg (m+n)]

/-- A nonzero displacement in the area-six equilateral half-period lattice
cannot have rational squared length. -/
theorem rational_period_obstruction (q : ℚ) (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) :
    (q : ℝ) ≠ 2 * Real.sqrt 3 * (eisenstein m n : ℝ) := by
  intro eq
  have hp : (0:ℝ) < (eisenstein m n : ℝ) := by exact_mod_cast norm_pos m n h
  have irr : Irrational (Real.sqrt 3) := by simpa using Nat.prime_three.irrational_sqrt
  apply irr.ne_rat (q / (2 * (eisenstein m n : ℚ)))
  push_cast
  apply (eq_div_iff (by positivity)).2
  linarith

#print axioms rational_period_obstruction
end Refold
