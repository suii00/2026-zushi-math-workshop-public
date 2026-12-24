import Std

namespace CyclicMex

/-- The kernel of subtraction by `[a, 2*a, -a]` on a residue class.
The integer lift permits direct use of a positive period dividing `c+a`. -/
theorem short_gap (z : Int → Bool) {a w : Int} {d : Nat}
    (kernel : ∀ x : Int, z x = (!(z (x-a)) && !(z (x-2*a)) && !(z (x+a))))
    (zero : z w = true) (older : z (w-(d : Int)*a) = true) (positive : 0 < d)
    (inside : ∀ j : Nat, 0 < j → j < d → z (w-(j : Int)*a) = false) :
    (d = 3 ∨ d = 4) ∧
      (d = 4 → z (w-2*a) = false ∧ z (w-4*a) = true) := by
  have lower : 3 ≤ d := by
    by_cases h : 3 ≤ d
    · exact h
    · have sizes : d = 1 ∨ d = 2 := by omega
      have eq := kernel w
      rcases sizes with rfl | rfl
      · have ord : z (w-a) = true := by simpa using older
        simp [zero, ord] at eq
      · have ord : z (w-2*a) = true := by simpa using older
        simp [zero, ord] at eq
  have upper : d ≤ 4 := by
    by_cases h : d ≤ 4
    · exact h
    · have x1 : z (w-a) = false := by simpa using inside 1 (by omega) (by omega)
      have x2 : z (w-2*a) = false := by simpa using inside 2 (by omega) (by omega)
      have x3 : z (w-3*a) = false := by simpa using inside 3 (by omega) (by omega)
      have x4 : z (w-4*a) = false := by simpa using inside 4 (by omega) (by omega)
      have eq := kernel (w-2*a)
      have c1 : w-2*a-a = w-3*a := by omega
      have c2 : w-2*a-2*a = w-4*a := by omega
      have c3 : w-2*a+a = w-a := by omega
      rw [c1, c2, c3] at eq
      simp [x1, x2, x3, x4] at eq
  refine ⟨by omega, ?_⟩
  intro hd
  subst d
  exact ⟨by simpa using inside 2 (by omega) (by omega), by simpa using older⟩

#print axioms short_gap
end CyclicMex
