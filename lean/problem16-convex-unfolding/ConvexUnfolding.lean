module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# A convex unfolding requires two sharp vertices

The finite angle data of a polygonal boundary gluing suffice for the obstruction.
Angles are measured in half-turns, and boundary subdivision points are allowed.
-/

public section

namespace ConvexUnfolding

open scoped BigOperators Classical

/-- The boundary and cone angles of a finite polygon gluing with spherical cell counts.
`Boundary` indexes subdivision points on the boundary circle and `Vertex` indexes their
classes after gluing. There is one open two-cell, and each glued edge has two sides. -/
structure SphericalAngleGluing {Boundary Vertex : Type*} [Fintype Boundary] [Fintype Vertex]
    (boundaryAngle : Boundary → ℝ) (coneAngle : Vertex → ℝ) where
  toVertex : Boundary → Vertex
  onto : Function.Surjective toVertex
  gluedEdges : ℕ
  boundary_count : Fintype.card Boundary = 2 * gluedEdges
  euler_count : Fintype.card Vertex + 1 = gluedEdges + 2
  angle_sum : ∀ v, coneAngle v = ∑ p : Boundary with toVertex p = v, boundaryAngle p

variable {Boundary Vertex : Type*} [Fintype Boundary] [Fintype Vertex]

private theorem SphericalAngleGluing.boundary_vertex_count {boundaryAngle : Boundary → ℝ}
    {coneAngle : Vertex → ℝ} (gluing : SphericalAngleGluing boundaryAngle coneAngle) :
    Fintype.card Boundary + 2 = 2 * Fintype.card Vertex := by
  have hBoundary := gluing.boundary_count
  have hEuler := gluing.euler_count
  omega

private theorem two_singleton_fibers (f : Boundary → Vertex) (onto : Function.Surjective f)
    (count : Fintype.card Boundary + 2 = 2 * Fintype.card Vertex) :
    ∃ v w, v ≠ w ∧
      (Finset.univ.filter fun p => f p = v).card = 1 ∧
      (Finset.univ.filter fun p => f p = w).card = 1 := by
  classical
  let size (v : Vertex) := (Finset.univ.filter fun p => f p = v).card
  let isSingleton (v : Vertex) := size v = 1
  let singletons := Finset.univ.filter isSingleton
  let others := Finset.univ.filter fun v => ¬isSingleton v
  have positive (v : Vertex) : 0 < size v := by
    obtain ⟨p, hp⟩ := onto v
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  have total : (∑ v : Vertex, size v) = Fintype.card Boundary := by
    simpa only [size, Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
        (by simp)).symm
  have card_split : singletons.card + others.card = Fintype.card Vertex := by
    simpa only [singletons, others, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) isSingleton
  have sum_split : (∑ v ∈ singletons, size v) + (∑ v ∈ others, size v) =
      ∑ v : Vertex, size v :=
    Finset.sum_filter_add_sum_filter_not Finset.univ isSingleton size
  have single_sum : (∑ v ∈ singletons, size v) = singletons.card := by
    calc
      (∑ v ∈ singletons, size v) = ∑ _v ∈ singletons, 1 := by
        exact Finset.sum_congr rfl fun _v hv => (Finset.mem_filter.mp hv).2
      _ = singletons.card := by simp
  have other_sum : 2 * others.card ≤ ∑ v ∈ others, size v := by
    calc
      2 * others.card = ∑ _v ∈ others, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ others, size v := by
        apply Finset.sum_le_sum
        intro v hv
        have hne : size v ≠ 1 := (Finset.mem_filter.mp hv).2
        have hpos := positive v
        omega
  have hsingle : 1 < singletons.card := by omega
  obtain ⟨v, hv, w, hw, hne⟩ := Finset.one_lt_card.mp hsingle
  exact ⟨v, w, hne, (Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hw).2⟩

private theorem SphericalAngleGluing.two_singleton_marks {boundaryAngle : Boundary → ℝ}
    {coneAngle : Vertex → ℝ} (gluing : SphericalAngleGluing boundaryAngle coneAngle) :
    ∃ p q, gluing.toVertex p ≠ gluing.toVertex q ∧
      coneAngle (gluing.toVertex p) = boundaryAngle p ∧
      coneAngle (gluing.toVertex q) = boundaryAngle q := by
  classical
  obtain ⟨v, w, hne, hv, hw⟩ :=
    two_singleton_fibers gluing.toVertex gluing.onto gluing.boundary_vertex_count
  have mark_of_singleton (u : Vertex)
      (hu : (Finset.univ.filter fun p => gluing.toVertex p = u).card = 1) :
      ∃ p, gluing.toVertex p = u ∧ coneAngle (gluing.toVertex p) = boundaryAngle p := by
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hu
    have hmem : p ∈ Finset.univ.filter fun r => gluing.toVertex r = u := by simp [hp]
    have image := (Finset.mem_filter.mp hmem).2
    exact ⟨p, image, by rw [image, gluing.angle_sum u, hp, Finset.sum_singleton]⟩
  obtain ⟨p, hp, hpa⟩ := mark_of_singleton v hv
  obtain ⟨q, hq, hqa⟩ := mark_of_singleton w hw
  exact ⟨p, q, by simpa [hp, hq] using hne, hpa, hqa⟩

/-- A convex polygon gluing has two distinct vertices with curvature at least a half-turn.
In half-turn units this says that their cone angles are at most `1`. -/
theorem SphericalAngleGluing.two_sharp_vertices {boundaryAngle : Boundary → ℝ}
    {coneAngle : Vertex → ℝ} (gluing : SphericalAngleGluing boundaryAngle coneAngle)
    (convex : ∀ p, boundaryAngle p ≤ 1) :
    ∃ v w, v ≠ w ∧ coneAngle v ≤ 1 ∧ coneAngle w ≤ 1 := by
  obtain ⟨p, q, hpq, hp, hq⟩ := gluing.two_singleton_marks
  exact ⟨gluing.toVertex p, gluing.toVertex q, hpq,
    by simpa only [hp] using convex p, by simpa only [hq] using convex q⟩

/-- A cube corner has three right angles. Other marked points on its surface are flat. -/
noncomputable def cubeConeAngle {Flat : Type*} : Fin 8 ⊕ Flat → ℝ
  | .inl _ => 3 * (1 / 2)
  | .inr _ => 2

/-- A regular tetrahedron corner has three angles of one third of a half-turn. -/
noncomputable def regularTetrahedronConeAngle {Flat : Type*} : Fin 4 ⊕ Flat → ℝ
  | .inl _ => 3 * (1 / 3)
  | .inr _ => 2

/-- Six marked boundary intervals, as in the unfolding along three cut edges,
give at most four true corners, since two of the marks must have straight angles. -/
theorem at_most_four_corners_with_six_marks {Flat : Type*} [Fintype Flat]
    {boundaryAngle : Boundary → ℝ}
    (gluing : SphericalAngleGluing boundaryAngle (regularTetrahedronConeAngle (Flat := Flat)))
    (convex : ∀ p, boundaryAngle p ≤ 1) (six : Fintype.card Boundary = 6) :
    (Finset.univ.filter fun p => boundaryAngle p < 1).card ≤ 4 := by
  obtain ⟨p, q, himages, hp, hq⟩ := gluing.two_singleton_marks
  have distinct : p ≠ q := fun h => himages (congrArg gluing.toVertex h)
  have straight (r : Boundary)
      (angle : regularTetrahedronConeAngle (gluing.toVertex r) = boundaryAngle r) :
      boundaryAngle r = 1 := by
    have h := convex r
    rw [← angle] at h ⊢
    revert h
    cases gluing.toVertex r <;> norm_num [regularTetrahedronConeAngle]
  have hp' := straight p hp
  have hq' := straight q hq
  calc
    (Finset.univ.filter fun r => boundaryAngle r < 1).card ≤
        ((Finset.univ.erase p).erase q).card := by
      apply Finset.card_le_card
      intro r hr
      have h := (Finset.mem_filter.mp hr).2
      have hrp : r ≠ p := fun eq => (ne_of_lt h) ((congrArg boundaryAngle eq).trans hp')
      have hrq : r ≠ q := fun eq => (ne_of_lt h) ((congrArg boundaryAngle eq).trans hq')
      simp [hrp, hrq]
    _ = 4 := by
      rw [Finset.card_erase_of_mem (by simp [distinct.symm]),
        Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, six]

/-- The actual corners are the marked points with angle strictly below a half-turn.
A convex development of a regular tetrahedron has at most six such points. -/
theorem at_most_six_corners {Flat : Type*} [Fintype Flat] {boundaryAngle : Boundary → ℝ}
    (gluing : SphericalAngleGluing boundaryAngle (regularTetrahedronConeAngle (Flat := Flat)))
    (convex : ∀ p, boundaryAngle p ≤ 1) :
    (Finset.univ.filter fun p => boundaryAngle p < 1).card ≤ 6 := by
  let corners := Finset.univ.filter fun p => boundaryAngle p < 1
  let fiber (v : Fin 4 ⊕ Flat) := Finset.univ.filter fun p => gluing.toVertex p = v
  let cornerFiber (v : Fin 4 ⊕ Flat) := corners.filter fun p => gluing.toVertex p = v
  let credit : Fin 4 ⊕ Flat → ℕ
    | .inl _ => 3
    | .inr _ => 0
  have corner_le (v : Fin 4 ⊕ Flat) : (cornerFiber v).card ≤ (fiber v).card :=
    Finset.card_le_card fun p hp => Finset.mem_filter.mpr
      ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2⟩
  have angle_eq (v : Fin 4 ⊕ Flat) :
      regularTetrahedronConeAngle v = ∑ p ∈ fiber v, boundaryAngle p := by
    rw [gluing.angle_sum v]
    apply Finset.sum_congr
    · ext p
      simp [fiber]
    · intros
      rfl
  have angle_le (v : Fin 4 ⊕ Flat) : regularTetrahedronConeAngle v ≤ ((fiber v).card : ℝ) := by
    rw [angle_eq v]
    calc
      (∑ p ∈ fiber v, boundaryAngle p) ≤ ∑ _p ∈ fiber v, (1 : ℝ) :=
        Finset.sum_le_sum fun p _ => convex p
      _ = ((fiber v).card : ℝ) := by simp
  have angle_lt (v : Fin 4 ⊕ Flat) (h : 0 < (cornerFiber v).card) :
      regularTetrahedronConeAngle v < ((fiber v).card : ℝ) := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp h
    have hmem := Finset.mem_filter.mp hp
    rw [angle_eq v]
    calc
      (∑ q ∈ fiber v, boundaryAngle q) < ∑ _q ∈ fiber v, (1 : ℝ) := by
        apply Finset.sum_lt_sum (fun q _ => convex q)
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hmem.2⟩,
          (Finset.mem_filter.mp hmem.1).2⟩
      _ = ((fiber v).card : ℝ) := by simp
  have local_bound (v : Fin 4 ⊕ Flat) :
      (cornerFiber v).card + 6 ≤ 3 * (fiber v).card + credit v := by
    have hcorners := corner_le v
    have hangle := angle_le v
    by_cases h : 0 < (cornerFiber v).card
    · have hstrict := angle_lt v h
      cases v with
      | inl vertex =>
        norm_num [regularTetrahedronConeAngle] at hstrict
        have hsize : 1 < (fiber (.inl vertex)).card := by exact_mod_cast hstrict
        dsimp only [credit]
        omega
      | inr point =>
        norm_num [regularTetrahedronConeAngle] at hstrict
        have hsize : 2 < (fiber (.inr point)).card := by exact_mod_cast hstrict
        dsimp only [credit]
        omega
    · cases v with
      | inl vertex =>
        obtain ⟨p, hp⟩ := gluing.onto (.inl vertex)
        have hsize : 0 < (fiber (.inl vertex)).card :=
          Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
        dsimp only [credit]
        omega
      | inr point =>
        norm_num [regularTetrahedronConeAngle] at hangle
        have hsize : 2 ≤ (fiber (.inr point)).card := by exact_mod_cast hangle
        dsimp only [credit]
        omega
  have total_corners : (∑ v, (cornerFiber v).card) = corners.card := by
    exact (Finset.card_eq_sum_card_fiberwise (f := gluing.toVertex) (s := corners)
      (t := Finset.univ) (by simp)).symm
  have total_boundary : (∑ v, (fiber v).card) = Fintype.card Boundary := by
    simpa only [Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise (f := gluing.toVertex) (s := Finset.univ)
        (t := Finset.univ) (by simp)).symm
  have total_credit : (∑ v, credit v) = 12 := by
    simp [Fintype.sum_sum_type, credit]
  have total : corners.card + 6 * Fintype.card (Fin 4 ⊕ Flat) ≤ 3 * Fintype.card Boundary + 12 := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, total_corners, total_boundary,
      total_credit, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Nat.mul_comm] using
      (Finset.sum_le_sum (s := Finset.univ) fun v _ => local_bound v)
  have count : Fintype.card Boundary + 2 = 2 * Fintype.card (Fin 4 ⊕ Flat) :=
    gluing.boundary_vertex_count
  change corners.card ≤ 6
  omega

/-- There is no convex polygon boundary gluing with the cone angles of a cube. -/
theorem no_convex_cube_gluing {Flat : Type*} [Fintype Flat] {boundaryAngle : Boundary → ℝ}
    (convex : ∀ p, boundaryAngle p ≤ 1) :
    ¬ Nonempty (SphericalAngleGluing boundaryAngle (cubeConeAngle (Flat := Flat))) := by
  rintro ⟨gluing⟩
  obtain ⟨v, _, _, hv, _⟩ := gluing.two_sharp_vertices convex
  cases v <;> norm_num [cubeConeAngle] at hv

/-- Even allowing the two gluings to use separately subdivided boundaries,
there is no convex cube–regular-tetrahedron common unfolding in this angle model. -/
theorem no_convex_common_gluing {TetraBoundary CubeFlat TetraFlat : Type*}
    [Fintype TetraBoundary] [Fintype CubeFlat] [Fintype TetraFlat]
    {cubeBoundaryAngle : Boundary → ℝ} {tetraBoundaryAngle : TetraBoundary → ℝ}
    (convex : ∀ p, cubeBoundaryAngle p ≤ 1) :
    ¬ (Nonempty (SphericalAngleGluing cubeBoundaryAngle (cubeConeAngle (Flat := CubeFlat))) ∧
      Nonempty (SphericalAngleGluing tetraBoundaryAngle
        (regularTetrahedronConeAngle (Flat := TetraFlat)))) :=
  fun h => no_convex_cube_gluing convex h.1

end ConvexUnfolding
