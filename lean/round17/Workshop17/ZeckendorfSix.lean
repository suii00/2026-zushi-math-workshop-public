/-
Problem 03. All 49 ordered rows, and opposite optimal first moves
in the equal-six row. The finite table is checked in Certificate.
-/
import Workshop17.ZeckendorfBridge
import Workshop17.Certificate

namespace Workshop17.Zeckendorf
open Tile

/-- Exact evaluation on an arbitrary tile, for both orders of a,b. -/
theorem classify {a b x n : Nat} (ha : a ≤ 6) (hb : b ≤ 6) (c : Covers x n) (r : Nat) :
    Nim.Lose 2 a b n r ↔ Entry dataTable position a b x (n-start x) r :=
  (verified.classification ha hb n r).trans (pred_iff c)

/-- An unconditional theorem about the game, with arbitrary cap. -/
theorem six_shifted {j : Nat} (hj : 14 ≤ j) (r : Nat) :
    Nim.Lose 2 6 6 (F j - 8) r ↔ r < F j - 8 := by
  have z := Z.single hj
  have pos := fib_pos (j := j) (by omega)
  have a := verified.at_peak (a := 6) (b := 6) (r := r) (by decide) (by decide)
    (by decide) z
  rw [(First.single (j := j) (by omega)).parent_eq] at a
  change Pred dataTable position 6 6 (F j-8) r ↔
    F j = 0 ∨ r < (F j-8) - 0 at a
  rw [verified.classification (by decide) (by decide),a]
  omega

theorem six_shifted_sole {j : Nat} (hj : 14 ≤ j) :
    Nim.Sole 2 6 6 (F j-8) (F j-8) := by
  have h := positive14 (Z.single hj) (fib_pos (by omega))
  rw [Nim.equal_test (by omega),six_shifted hj]
  omega

theorem six_fib_threshold {j : Nat} (hj : 14 ≤ j) (r : Nat) :
    Nim.Lose 2 6 6 (F j) r ↔ r < 1 := by
  have z := Z.single hj
  have pos := fib_pos (j := j) (by omega)
  have bound := positive14 z pos
  have cover : Covers (F j) (F j) := by
    have := width_min (kind (F j))
    unfold Covers start
    exact ⟨z,by omega,by omega⟩
  have value : ∀ t, t ≠ P → dataTable 6 6 t 8 = 1 := by
    intro t
    cases t with
    | P => exact fun h => False.elim (h rfl)
    | S | O | E => intro _; decide +kernel
  have ne : kind (F j) ≠ P := mt kind_P.mp (by omega)
  rw [classify (by decide) (by decide) cover, Entry,
      show F j - start (F j) = 8 by unfold start; omega, value _ ne]
  simp

theorem six_unit {j : Nat} (hj : 14 ≤ j) : Nim.Win 2 6 6 (F j) 1 := by
  by_cases w : Nim.Win 2 6 6 (F j) 1
  · exact w
  have l : Nim.Lose 2 6 6 (F j) 1 := by
    apply Nim.lose_iff.mpr
    intro d le wd
    have := wd.1
    have eq : d = 1 := by omega
    exact w (eq ▸ wd)
  have := (six_fib_threshold hj 1).mp l
  omega

theorem six_fib :
    (∀ j, 14 ≤ j → Nim.Sole 2 6 6 (F j - 8) (F j - 8)) ∧
    (∀ j, 14 ≤ j → Nim.Win 2 6 6 (F j) 1) :=
  ⟨fun _ hj => six_shifted_sole hj, fun _ hj => six_unit hj⟩


theorem sole_tail {n : Nat} (hn : 369 ≤ n) :
    Nim.Sole 2 6 6 n n ↔ ∃ j, 14 ≤ j ∧ n = F j - 8 := by
  constructor
  · intro h
    have l : Nim.Lose 2 6 6 n (n-1) := by
      apply Nim.lose_iff.mpr
      intro e le w
      have := h.2 e w
      omega
    obtain ⟨x,c⟩ := covering n
    have xp : 0 < x := by
      by_cases hz : x = 0
      · subst x
        have := c.2.2
        rw [kind_zero, show start 0 = 0 from rfl, show width P = 369 from rfl] at this
        omega
      · omega
    have p := (classify (by decide) (by decide) c (n-1)).mp l
    have hi := verified.bounded (by decide : 6 ≤ 6) (by decide : 6 ≤ 6) c
    unfold Entry at p
    split at p
    · rename_i e
      have eq := ((verified.peak_cell (by decide) (by decide) c).mp e).2
      change n = x - 8 at eq
      change x = 0 ∨ n-1 < (x-8) - (parent x - 8) at p
      have empty : parent x = 0 := by
        by_cases hz : parent x = 0
        · exact hz
        have := positive14 (parent_mem c.1 xp) (by omega)
        omega
      have first := first_of_pos xp
      refine ⟨index x, first.upper c.1, ?_⟩
      have := first.eq
      omega
    · omega
  · rintro ⟨j,hj,rfl⟩
    exact six_shifted_sole hj

private theorem prefix_check :
    (List.range 369).all (fun i =>
      decide (6 < i → (i ≤ dataTable 6 6 P i ↔
        i = 12 ∨ i = 20 ∨ i = 33 ∨ i = 54 ∨ i = 88 ∨ i = 136 ∨ i = 228))) = true := by
  decide +kernel

theorem sole_prefix {n : Nat} (hn : 6 < n) (ns : n < 369) :
    Nim.Sole 2 6 6 n n ↔
      n = 12 ∨ n = 20 ∨ n = 33 ∨ n = 54 ∨ n = 88 ∨ n = 136 ∨ n = 228 := by
  have c : Covers 0 n := ⟨.zero _, by unfold start; omega, by rw [kind_zero]; exact ns⟩
  have chk := of_decide_eq_true
    (List.all_eq_true.mp prefix_check n (List.mem_range.mpr ns))
  have nz : dataTable 6 6 P n ≠ 0 := by
    intro hz
    have eq := (verified.pattern 6 6 (by decide) (by decide) P n ns).mp hz
    have z : 0 = n := eq.2
    omega
  have rule := Nim.sole_iff (k := 2) (a := 6) (b := 6) (c := 0) (n := n) (r := n-1)
    (by decide) (Nim.equal_zero (by decide) 6) (by omega) (by omega) (by omega)
  rw [Nat.sub_zero] at rule
  rw [rule,classify (by decide) (by decide) c, Entry, kind_zero,
      show start 0 = 0 from rfl,Nat.sub_zero, ite_eq_right nz, ← chk hn]
  omega

/-- All cases in which taking the whole third heap is the only winning move, for n > 6. -/
theorem sole_iff_six {n : Nat} (hn : 6 < n) :
    Nim.Sole 2 6 6 n n ↔
      n = 12 ∨ n = 20 ∨ n = 33 ∨ n = 54 ∨ n = 88 ∨ n = 136 ∨ n = 228 ∨
      ∃ j, 14 ≤ j ∧ n = F j - 8 := by
  by_cases tail : 369 ≤ n
  · rw [sole_tail tail]
    repeat
      rw [or_iff_right (by omega)]
  · rw [sole_prefix hn (by omega)]
    have neg : ¬∃ j, 14 ≤ j ∧ n = F j - 8 := by
      rintro ⟨j,hj,he⟩
      have := positive14 (Z.single hj) (fib_pos (by omega))
      omega
    simp [neg]

#print axioms six_fib
#print axioms sole_iff_six
#print axioms classify

end Workshop17.Zeckendorf
