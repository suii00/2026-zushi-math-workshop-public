/-
Finite-cap refinement of the uncomplemented row (3,4).
We check its 1,356 entries against the three-value digit formula and
lift them using the Zeckendorf expansion of the high part of each tile.
-/
import Workshop17.ZeckendorfSix

namespace Workshop17.Zeckendorf
open Tile

/-- Subtract a Fibonacci term of the same index parity as the first
occupied digit. The new least digit has index at least k+1. -/
theorem subtract_same_parity {x j t k : Nat} (f : First x j t)
    (hk : 2 ≤ k) (kj : k ≤ j) (par : k%2 = j%2) :
    Z (k+1) (x - F k) := by
  by_cases eq : k = j
  · subst j
    rw [f.eq, Nat.add_sub_cancel]
    exact f.tail.weaken (by omega)
  have lo : k+2 ≤ j := by omega
  have sub := subtract_same_parity (k := k+2) f (by omega) lo (by omega)
  have := fib_mono lo
  have := f.eq
  have := fib_rec k
  rw [show x - F k = x - F (k+2) + F (k+1) by omega]
  exact .cons (Nat.le_refl _) sub
termination_by j-k
decreasing_by omega

noncomputable def threshold34 (n : Nat) : Nat :=
  if index n = 3 then 2 else
  if index n = 2 ∧ index (parent n) = 4 then 3 else 1

private theorem index_bound {x k : Nat} (h : Z k x) : index x = 0 ∨ k ≤ index x := by
  by_cases e : x = 0
  · subst x; left; rfl
  · exact .inr ((first_of_pos (by omega : 0 < x)).upper h)

private theorem digit_formula {k y : Nat} (hy : Z k y) (h : 5 ≤ k) :
    threshold34 y = 1 ∧ threshold34 (y+1) = 1 ∧ threshold34 (y+2) = 2 := by
  have one : First (y+1) 2 y := ⟨by decide, hy.weaken (by omega), rfl⟩
  have two : First (y+2) 3 y := ⟨by decide, hy.weaken h, rfl⟩
  have := index_bound hy
  unfold threshold34
  rw [one.index_eq,one.parent_eq,two.index_eq]
  have ne : index y ≠ 4 := by omega
  have nt : index y ≠ 2 := by omega
  have ns : index y ≠ 3 := by omega
  simp [ne,nt,ns]

private theorem digit_formula_more {y : Nat} (hy : Z 6 y) :
    threshold34 (y+3) = 1 ∧ threshold34 (y+4) = 3 := by
  have a : First (y+3) 4 y := ⟨by decide,hy,rfl⟩
  have b : First (y+4) 2 (y+3) := ⟨by decide,a.mem,rfl⟩
  simp [threshold34, b.index_eq,b.parent_eq,a.index_eq]

/-- A successful scan proves that m may be appended using indices from
k to cap. No claim of completeness of this finite test is needed. -/
private def reach (k m : Nat) : Nat → Bool
  | 0 => m == 0
  | j+1 =>
    if k ≤ j+1 ∧ F (j+1) ≤ m then reach k (m-F (j+1)) (j-1)
    else reach k m j

private theorem reach_sound {k m cap y : Nat} (hk : 2 ≤ k)
    (hy : Z (max k (cap+2)) y) (ok : reach k m cap = true) : Z k (y+m) := by
  induction cap using Nat.strongRecOn generalizing m y with
  | ind cap ih =>
    cases cap with
    | zero =>
      simp [reach] at ok
      subst m
      exact hy.weaken (by omega)
    | succ j =>
      rw [reach] at ok
      split at ok
      · rename_i h
        have hi : Z (j+1) (y+F (j+1)) := .cons (Nat.le_refl _) (hy.weaken (by omega))
        rw [show y+m=y+F (j+1)+(m-F (j+1)) by omega]
        exact ih (j-1) (by omega) (hi.weaken (by omega)) ok
      · exact ih j (by omega) (hy.weaken (by omega)) ok

private def lowCheck (cap m v : Nat) : Bool :=
  (v == 1 && reach 5 m cap) ||
  (v == 1 && decide (1 ≤ m) && reach 5 (m-1) cap) ||
  (v == 2 && decide (2 ≤ m) && reach 5 (m-2) cap) ||
  (v == 1 && decide (3 ≤ m) && reach 6 (m-3) cap) ||
  (v == 3 && decide (4 ≤ m) && reach 6 (m-4) cap)

private theorem low_sound {cap m v y : Nat} (h : Z (cap+2) y)
    (hc : 4 ≤ cap) (test : lowCheck cap m v = true) : threshold34 (y+m) = v := by
  simp only [lowCheck, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at test
  rcases test with (((⟨rfl,ok⟩ | ⟨⟨rfl,b⟩,ok⟩) | ⟨⟨rfl,b⟩,ok⟩) | ⟨⟨rfl,b⟩,ok⟩) | ⟨⟨rfl,b⟩,ok⟩
  · exact (digit_formula (reach_sound (by omega) (h.weaken (by omega)) ok) (by omega)).1
  · rw [show y+m=y+(m-1)+1 by omega]
    exact (digit_formula (reach_sound (by omega) (h.weaken (by omega)) ok) (by omega)).2.1
  · rw [show y+m=y+(m-2)+2 by omega]
    exact (digit_formula (reach_sound (by omega) (h.weaken (by omega)) ok) (by omega)).2.2
  · rw [show y+m=y+(m-3)+3 by omega]
    exact (digit_formula_more (reach_sound (by omega) (h.weaken (by omega)) ok)).1
  · rw [show y+m=y+(m-4)+4 by omega]
    exact (digit_formula_more (reach_sound (by omega) (h.weaken (by omega)) ok)).2


private def digitsOK (t : Tile) (u : Nat) : Bool :=
  let v := dataTable 3 4 t u
  match t with
  | P => lowCheck 13 u v
  | S => if u < 8 then lowCheck 5 u v else lowCheck 12 (u-8) v
  | O => if u < 8 then lowCheck 6 (u+5) v else lowCheck 13 (u-8) v
  | E => if u < 8 then lowCheck 5 u v else lowCheck 13 (u-8) v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_digits (t : Tile) : every (digitsOK t) (width t) = true := by
  cases t <;> decide +kernel

private theorem row_digit {x n : Nat} (c : Covers x n) :
    threshold34 n = dataTable 3 4 (kind x) (n-start x) := by
  let u := n-start x
  have test := every_iff.mp (checked_digits (kind x)) u c.offset
  change threshold34 n = dataTable 3 4 (kind x) u
  have hx := c.1
  have lo := c.2.1
  have ne : n = start x + u := by unfold u; omega
  by_cases zero : x = 0
  · subst x
    rw [kind_zero] at test ⊢
    have z : Z (13+2) 0 := .zero _
    have r := low_sound z (by decide) (show lowCheck 13 u _ = true from test)
    simpa [u,start] using r
  have xp : 0 < x := by omega
  have a := first_of_pos xp
  have ix := a.upper hx
  have xm := positive14 hx xp
  unfold start at ne
  by_cases short : u < 8
  · by_cases odd : index x % 2 = 1
    · rw [kind_O xp (by omega) odd] at test ⊢
      simp only [digitsOK,ite_eq_left short] at test
      have h := subtract_same_parity (k := 7) a (by decide) (by omega) (by omega)
      rw [show F 7 = 13 by decide] at h
      have r := low_sound h (by decide) test
      rwa [show x-13+(u+5)=n by omega] at r
    · have h := subtract_same_parity (k := 6) a (by decide) (by omega) (by omega)
      rw [show F 6 = 8 by decide] at h
      by_cases low : index x = 14
      · rw [kind_S xp low] at test ⊢
        simp only [digitsOK,ite_eq_left short] at test
        have r := low_sound h (by decide) test
        rwa [show x-8+u=n by omega] at r
      · rw [kind_E xp (by omega) (by omega)] at test ⊢
        simp only [digitsOK,ite_eq_left short] at test
        have r := low_sound h (by decide) test
        rwa [show x-8+u=n by omega] at r
  · have nn : n = x + (u-8) := by omega
    rw [nn]
    by_cases low : index x = 14
    · rw [kind_S xp low] at test ⊢
      simp only [digitsOK,ite_eq_right short] at test
      exact low_sound hx (by decide) test
    · have z : Z 15 x := a.mem.weaken (by omega)
      by_cases odd : index x % 2 = 1
      · rw [kind_O xp (by omega) odd] at test ⊢
        simp only [digitsOK,ite_eq_right short] at test
        exact low_sound z (by decide) test
      · rw [kind_E xp (by omega) (by omega)] at test ⊢
        simp only [digitsOK,ite_eq_right short] at test
        exact low_sound z (by decide) test


/-- The complete cap classification of the row (3,4). Its minimum
winning move has size 2 for z(n) = 2, size 3 for (z(n),z₂(n)) = (1,3),
and size 1 otherwise. -/
theorem three_four (n r : Nat) : Nim.Lose 2 3 4 n r ↔ r < threshold34 n := by
  obtain ⟨x,c⟩ := covering n
  have pos : threshold34 n ≠ 0 := by
    unfold threshold34
    split
    · decide
    · split <;> decide
  rw [classify (by decide) (by decide) c, Entry, ← row_digit c, ite_eq_right pos]

theorem three_four_moves (n : Nat) :
    ∃ d, d ≤ 3 ∧ Nim.Win 2 3 4 n d := by
  have upper : threshold34 n ≤ 3 := by
    unfold threshold34
    split
    · decide
    · split <;> decide
  by_cases h : ∃ d, d ≤ 3 ∧ Nim.Win 2 3 4 n d
  · exact h
  have l := Nim.lose_iff.mpr (show ∀ d, d ≤ 3 → ¬Nim.Win 2 3 4 n d from
    fun d le w => h ⟨d,le,w⟩)
  have := (three_four n 3).mp l
  omega

/-- Theorem 19 of Larsson and Rubinstein-Salzedo, derived independently. -/
theorem three_four_no_complement (n : Nat) : ¬Nim.Complement 2 3 4 n := by
  obtain ⟨d,_,w⟩ := three_four_moves n
  exact fun h => h d w

#print axioms three_four
#print axioms three_four_no_complement

end Workshop17.Zeckendorf
