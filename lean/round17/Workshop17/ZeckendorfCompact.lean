/-
The shifted equal-six formula above the small threshold range.
Compare the equal-six tile with the one-heap tile eight positions ahead.
The next tile is needed only in the last eight positions.
-/
import Workshop17.ZeckendorfSix
import Workshop17.OneHeap

namespace Workshop17.Zeckendorf
open Tile

private def plusEight (t t' : Tile) (u : Nat) : Tile × Nat :=
  if u+8 < width t then (t,u+8) else (t',u+8-width t)

private def compareEight (t t' : Tile) (u : Nat) : Bool :=
  let next := plusEight t t' u
  let v := dataTable 6 6 t u
  let w := dataTable 0 0 next.1 next.2
  decide (u = 0 ∨ (0 < v ∧ 0 < w ∧ (v = w ∨ (v ≤ 21 ∧ w ≤ 21))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem plus_check (t t' : Tile) (e : Edge t t') (ne : t ≠ P) :
    every (compareEight t t') (width t) = true := by
  cases t <;> cases t' <;> simp [Edge] at e ne <;> decide +kernel

private theorem shift_tile {x y n : Nat} (h : Next 14 x y) (c : Covers x n) :
    ∃ z, Covers z (n+8) ∧
      plusEight (kind x) (kind y) (n-start x) = (kind z, n+8-start z) := by
  have sz := (next14 h).1
  have lo := c.2.1
  have hi := c.2.2
  have := width_min (kind y)
  unfold plusEight
  split
  · exact ⟨x,⟨c.1,by omega,by omega⟩,by rw [show n-start x+8=n+8-start x by omega]⟩
  · exact ⟨y,⟨h.2.1,by omega,by omega⟩,
           by rw [show n-start x+8-width (kind x)=n+8-start y by omega]⟩

/-- Above cap 20, a shift by eight converts the game on the equal pair
of sixes to the ordinary one-heap game, except for the total take. -/
theorem six_compact {n r : Nat} (hn : 369 ≤ n) (hr : 21 ≤ r) :
    Nim.Lose 2 6 6 n r ↔ r < n ∧ r < F (index (n+8)) := by
  obtain ⟨x,c⟩ := covering n
  have xp : 0 < x := by
    by_cases z : x = 0
    · subst x
      have := c.2.2
      rw [kind_zero, show start 0 = 0 from rfl, show width P = 369 from rfl] at this
      omega
    · omega
  have lo := c.2.1
  have xm := positive14 c.1 xp
  by_cases zero : n-start x = 0
  · have eq : n = x-8 := by unfold start at zero lo; omega
    have h := verified.at_peak (a := 6) (b := 6) (r := r)
      (by decide) (by decide) (by decide) c.1
    change Pred dataTable position 6 6 (x-8) r ↔ x = 0 ∨ r < x-8-(parent x-8) at h
    rw [verified.classification (by decide) (by decide), eq,h,
        show x-8+8=x by omega]
    have := (first_of_pos xp).eq
    omega
  obtain ⟨y,hy⟩ := has_next (by decide) c.1
  have chk := every_iff.mp
    (plus_check _ _ (next14 hy).2 (mt kind_P.mp (by omega))) _ c.offset
  obtain ⟨z,cz,eq⟩ := shift_tile hy c
  unfold compareEight at chk
  rw [eq] at chk
  simp only [decide_eq_true_eq,zero,false_or] at chk
  have ha := verified.bounded (a := 6) (b := 6) (by decide) (by decide) c
  have eq1 := (Nim.one_heap (first_of_pos (x := n+8) (by omega))).iff_loss r
  rw [classify (by decide) (by decide) cz, Entry, ite_eq_right (Nat.ne_of_gt chk.2.1)] at eq1
  rw [classify (by decide) (by decide) c, Entry, ite_eq_right (Nat.ne_of_gt chk.1)]
  omega

#print axioms six_compact


/-- A direct digit test for all third-pile wins retaining at least 369
stones, once the removal is at least 11. -/
theorem six_eleven {n d : Nat} (hd : 11 ≤ d) (ht : 369 ≤ n-d) :
    Nim.Win 2 6 6 n d ↔ 3*d < n ∧ 2*d < F (index (n-d+8)) := by
  constructor
  · intro w
    have := (six_compact ht (by omega : 21 ≤ 2*d)).mp (Nim.third w (by omega)).2
    omega
  · intro h
    exact ⟨by omega, .inr (.inr ⟨by omega,(six_compact ht (by omega)).mpr ⟨by omega,h.2⟩⟩)⟩



/-- The cutoff 21 cannot be decreased even for arbitrarily large n.
At n = F j + 13 for even j ≥ 16 the actual threshold is 1, while
the least digit of n+8 is 21. -/
theorem compact_obstruction {j : Nat} (hj : 16 ≤ j) (even : j%2 = 0) :
    F (index (F j + 13 + 8)) = 21 ∧
    ∀ r, 0 < r → ¬ Nim.Lose 2 6 6 (F j + 13) r := by
  have f := First.single (j := j) (by omega)
  have prev : First (F j + 13 + 8) 8 (F j) :=
    ⟨by decide, .single (by omega), rfl⟩
  have h := Z.single (k := 14) (j := j) (by omega)
  have hp := fib_pos (j := j) (by omega)
  have bnd := positive14 h hp
  have i := f.index_eq
  have t := kind_E hp (by omega) (by omega)
  have c : Covers (F j) (F j + 13) := by
    unfold Covers start
    have := width_min (kind (F j))
    exact ⟨h, by omega, by omega⟩
  refine ⟨by rw [prev.index_eq]; decide, ?_⟩
  intro r hr
  rw [classify (by decide) (by decide) c, Entry, t,
      show F j + 13 - start (F j) = 21 by unfold start; omega,
      show dataTable 6 6 E 21 = 1 by decide +kernel]
  simp; omega

/-- For d = 10 the digit test gives a false positive on the same family. -/
theorem eleven_sharp {j : Nat} (hj : 16 ≤ j) (even : j%2 = 0) :
    let n := F j + 23
    3*10 < n ∧ 2*10 < F (index (n-10+8)) ∧ ¬ Nim.Win 2 6 6 n 10 := by
  have := positive14 (Z.single (j := j) (by omega)) (fib_pos (by omega))
  obtain ⟨z,l⟩ := compact_obstruction hj even
  refine ⟨by omega,by change 20 < F (index (F j+13+8)); omega, ?_⟩
  intro w
  have loss := (Nim.third w (by decide)).2
  exact l 20 (by decide) loss

end Workshop17.Zeckendorf
