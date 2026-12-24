module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-! An exact certificate for a non-equilateral convex hexagonal development.
Coordinates use two unit vectors at 60 degrees, as in Akiyama–Nara §2.7. -/

public section

namespace TetrahedronHexagon

open scoped BigOperators

abbrev Point := ℚ × ℚ

@[expose] def vertex : Fin 6 → Point :=
  ![(-1/2, 1/4), (1/2, -1/4), (3/2, 1/4), (3/2, 3/4), (1/2, 5/4), (-1/2, 3/4)]

@[expose] def difference (p q : Point) : Point := (p.1 - q.1, p.2 - q.2)

@[expose] def determinant (p q : Point) : ℚ := p.1 * q.2 - p.2 * q.1

@[expose] def edge (i : Fin 6) : Point := difference (vertex (i + 1)) (vertex i)

/-- The signed area with the `i`th oriented edge, up to a positive factor. -/
@[expose] def signedSide (i : Fin 6) (p : Point) : ℚ :=
  determinant (edge i) (difference p (vertex i))

/-- Every other vertex is strictly to the left of each oriented side. -/
theorem strict_support :
    ∀ i j : Fin 6, j ≠ i → j ≠ i + 1 → 0 < signedSide i (vertex j) := by
  decide +kernel

@[expose] def doubledArea : ℚ := ∑ i : Fin 6, determinant (vertex i) (vertex (i + 1))

theorem doubled_area_eq : doubledArea = 4 := by decide +kernel

@[expose] def foldSide : Fin 4 → Fin 6 := ![0, 1, 3, 4]

@[expose] def foldPoint : Fin 4 → Point := ![(0, 0), (1, 0), (1, 1), (0, 1)]

@[expose] def midpoint (p q : Point) : Point := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)

theorem fold_points_are_midpoints :
    ∀ i : Fin 4, midpoint (vertex (foldSide i)) (vertex (foldSide i + 1)) = foldPoint i := by
  decide +kernel

theorem lattice_point_coordinates (x y : ℤ)
    (h : ∀ i : Fin 6, 0 ≤ signedSide i ((x : ℚ), (y : ℚ))) :
    (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  norm_num [signedSide, determinant, edge, difference, vertex] at h0 h1 h2 h3 h4 h5
  have xLower : (-1 : ℚ) < x := by linarith
  have xUpper : (x : ℚ) < 2 := by linarith
  have yLower : (-1 : ℚ) < y := by linarith
  have yUpper : (y : ℚ) < 2 := by linarith
  have hxLower : -1 < x := by exact_mod_cast xLower
  have hxUpper : x < 2 := by exact_mod_cast xUpper
  have hyLower : -1 < y := by exact_mod_cast yLower
  have hyUpper : y < 2 := by exact_mod_cast yUpper
  omega

/-- The squared Euclidean length in these oblique coordinates. -/
@[expose] def edgeLengthSquared (i : Fin 6) : ℚ :=
  let d := edge i
  d.1 ^ 2 + d.1 * d.2 + d.2 ^ 2

theorem edge_lengths_squared :
    ∀ i : Fin 6, edgeLengthSquared i = (![3/4, 7/4, 1/4, 3/4, 7/4, 1/4] : Fin 6 → ℚ) i := by
  decide +kernel

theorem not_equilateral : ¬ ∃ lengthSquared, ∀ i, edgeLengthSquared i = lengthSquared := by
  rintro ⟨s, hs⟩
  have h : edgeLengthSquared 0 ≠ edgeLengthSquared 1 := by decide +kernel
  exact h ((hs 0).trans (hs 1).symm)

end TetrahedronHexagon
