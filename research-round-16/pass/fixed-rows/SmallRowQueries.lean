import PassRows10

namespace PassNim.FixedRows

def query (r : Row) (scale x y z : Nat) : Bool :=
  r.atHeap (scale*z+x) == scale*z+y

/-- A whole residue period proves an unbounded arithmetic-progression query. -/
theorem query_residues (r : Row) (scale x y m lo : Nat) (accept : Nat → Bool)
    (pos : 0 < m) (start : r.start ≤ scale*lo+x) (bias : 32 ≤ scale*lo+x)
    (period : r.period ∣ scale*m)
    (finite : ∀ j : Fin m, query r scale x y (lo+j) = accept ((lo+j)%m))
    (z : Nat) (hz : lo ≤ z) : query r scale x y z = accept (z%m) := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    by_cases short : z < lo+m
    · have h := finite ⟨z-lo,by omega⟩
      simpa [Nat.add_sub_of_le hz] using h
    let v := z-m
    have early : lo ≤ v := by dsimp [v]; omega
    have smaller : v < z := by dsimp [v]; omega
    have eq : z = v+m := by dsimp [v]; omega
    have prev := ih v smaller early
    have lower := Nat.mul_le_mul_left scale early
    have move := r.shift (p := scale*m) (b := scale*v+x) (by omega) (by omega) period
    rw [eq, Nat.add_mod_right]
    unfold query at prev ⊢
    rw [Nat.mul_add, show scale*v+scale*m+x=scale*v+x+scale*m by omega, move,
      show scale*v+scale*m+y=scale*v+y+scale*m by omega]
    rw [← prev]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Nat.add_right_cancel_iff]

theorem row10_mod5 (y : Nat) (hy : 5 ≤ y) :
    Losing true 10 (32*y) (32*y+5) ↔ y%5=0 := by
  rw [losing_iff_value10 10 _ _ (by decide)]
  have h := query_residues (row 10) 32 0 5 5 5 (· == 0) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) y hy
  simpa [query, value] using congrArg (· = true) h |>.to_iff

theorem row9_mod5 (z : Nat) (hz : 5 ≤ z) :
    Losing true 9 (16*z+3) (16*z+8) ∧ Losing true 9 (16*z+5) (16*z+10) ↔ z%5=0 := by
  rw [losing_iff_value10 9 _ _ (by decide), losing_iff_value10 9 _ _ (by decide)]
  have first := query_residues (row 9) 16 3 8 5 5 (fun i => i==0 || i==2) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) z hz
  have second := query_residues (row 9) 16 5 10 5 5 (fun i => i==0 || i==3) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) z hz
  have one := (congrArg (· = true) first).to_iff
  have two := (congrArg (· = true) second).to_iff
  simp [query] at one two
  change ((row 9).atHeap _ = _ ∧ (row 9).atHeap _ = _) ↔ _
  rw [one, two]
  omega

#print axioms row9_mod5
#print axioms row10_mod5
end PassNim.FixedRows
