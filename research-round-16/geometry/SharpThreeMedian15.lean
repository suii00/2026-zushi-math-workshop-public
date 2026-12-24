import Incidence15
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SixNew.Incidence

def medianNormals : List Vec :=
  [⟨21, -4, -8⟩, ⟨-9, -1, 1⟩, ⟨-1, 1, 0⟩]

/-- Each certificate line is determined by old points, with old imbalance +2. -/
theorem median_normals_certificate :
    (medianNormals.all fun l =>
      2 ≤ (old.filter fun p => dot l p == 0).length &&
        (old.countP (fun p => dot l p > 0) : Int) - old.countP (fun p => dot l p < 0) == 2) = true := by
  decide +kernel

/-- The three closed positive halfplanes cannot contain the median new point. -/
theorem median_halfplanes_empty (x y : ℝ) :
    ¬ (0 ≤ 21*x - 4*y - 8 ∧ 0 ≤ -9*x - y + 1 ∧ 0 ≤ -x + y) := by
  rintro ⟨first, second, third⟩
  have sum := add_nonneg (add_nonneg (mul_nonneg (by norm_num : 0 ≤ (10 : ℝ)) first)
    (mul_nonneg (by norm_num : 0 ≤ (17 : ℝ)) second))
    (mul_nonneg (by norm_num : 0 ≤ (57 : ℝ)) third)
  linarith

#print axioms median_normals_certificate
#print axioms median_halfplanes_empty
end SixNew.Incidence
