import Workshop17.Spectrum
import Workshop17.ZeckendorfCompact

/-! The two exact cutoffs for the transfer of the entire large-move
spectrum to ordinary Fibonacci Nim. -/
namespace Workshop17.Nim

open Workshop17.Zeckendorf Workshop17.Zeckendorf.Tile

private def early (a n : Nat) :=
  if n < 369 then dataTable a a P n else dataTable a a S (n-369)

private theorem early_iff {a n : Nat} (ha : a ≤ 6) (hp : 0 < n) (hn : n < 377)
    (nz : 0 < early a n) (r : Nat) : Lose 2 a a n r ↔ r < early a n := by
  unfold early at *
  split at nz
  · rename_i h
    have c : Covers 0 n :=
      ⟨.zero _,by unfold start; omega,by rw [kind_zero]; exact h⟩
    rw [ite_eq_left h,classify ha ha c,Entry,kind_zero,
      show start 0 = 0 from rfl,Nat.sub_zero,ite_eq_right (Nat.ne_of_gt nz)]
  · rename_i h
    have k : kind (F 14) = S := kind_S (fib_pos (by decide)) (First.single (by decide)).index_eq
    have eq : start (F 14) = 369 := by rw [fib14]; decide
    have c : Covers (F 14) n := by
      rw [Covers,eq,k]
      refine ⟨Z.single (Nat.le_refl _),by omega,?_⟩
      simp only [width]; omega
    rw [ite_eq_right h,classify ha ha c,Entry,k,eq,ite_eq_right (Nat.ne_of_gt nz)]

private def cut (m : Nat) := if 315 ≤ m then 21 else max 22 (2*(359-m))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem early_check :
    every (fun m => decide (m = 0 ∨
      (0 < early 6 m ∧ 0 < early 0 (m+8) ∧
       (early 6 m = early 0 (m+8) ∨
        (early 6 m ≤ cut m ∧ early 0 (m+8) ≤ cut m))))) 369 = true := by
  decide +kernel

private theorem at_cut {m r : Nat} (hp : 0 < m) (hr : cut m ≤ r) :
    Lose 2 6 6 m r ↔ r < m ∧ Lose 2 0 0 (m+8) r := by
  by_cases lt : m < 369
  · have h := (of_decide_eq_true (every_iff.mp early_check m lt)).resolve_left (Nat.ne_of_gt hp)
    have always := jump (equal_zero (k := 2) (by decide) 6) hp
    have lim : Lose 2 6 6 m r → r < m :=
      fun l => Nat.lt_of_not_ge fun le => lose_iff.mp l m le always
    rw [early_iff (by decide) hp (by omega) h.1] at lim ⊢
    rw [early_iff (by decide) (by omega) (by omega) h.2.1]
    omega
  · have c : 21 ≤ r := by unfold cut at hr; split at hr <;> omega
    rw [six_compact (by omega) c, (one_heap (first_of_pos (by omega))).iff_loss]

/-- Exact transfer of losses. -/
theorem transfer_loss {m r : Nat} (hm : 315 ≤ m) (hr : 21 ≤ r) :
    Lose 2 6 6 m r ↔ r < m ∧ Lose 2 0 0 (m+8) r :=
  at_cut (by omega) (by unfold cut; rw [ite_eq_left hm]; exact hr)

theorem third_iff {a n d : Nat} (ha : a < d) (hd : d ≤ n) :
    Win 2 a a n d ↔ Lose 2 a a (n-d) (2*d) :=
  ⟨fun w => (third w (by omega)).2,
    fun l => ⟨by omega,.inr (.inr ⟨hd,l⟩)⟩⟩

/-- Transfer of all winning sizes d ≥ 11 including the exception at d = n. -/
theorem transfer {n d : Nat} (hn : 359 ≤ n) (hd : 11 ≤ d) :
    Win 2 6 6 n d ↔ d = n ∨ (3*d < n ∧ Win 2 0 0 (n+8) d) := by
  by_cases eq : d = n
  · subst d
    exact iff_of_true (jump (equal_zero (by decide) _) (by omega)) (.inl rfl)
  rw [or_iff_right eq]
  by_cases small : 3*d < n
  · rw [third_iff (by omega) (by omega),third_iff (by omega) (by omega),
        show n+8-d = n-d+8 by omega,at_cut (by omega) (by unfold cut; split <;> omega)]
    exact and_congr_left (fun _ => by omega)
  · exact iff_of_false (fun w => by have := equal_gap w (by omega); omega)
      (fun h => small h.1)

/-- Both lower bounds on n are best possible, already at the single
destination m = 314. The two thresholds there are 86 and 89. -/
theorem obstruction : ¬ Lose 2 6 6 314 88 ∧ Lose 2 0 0 322 88 ∧
    ¬ Win 2 6 6 358 44 ∧ 3*44 < 358 ∧ Win 2 0 0 (358+8) 44 := by
  have x : ¬ Lose 2 6 6 314 88 := by
    rw [early_iff (by decide) (by decide) (by decide) (by decide +kernel)]
    decide +kernel
  have y : Lose 2 0 0 322 88 := by
    rw [early_iff (by decide) (by decide) (by decide) (by decide +kernel)]
    decide +kernel
  exact ⟨x,y, fun w => x ((third_iff (by decide) (by decide)).mp w),by decide,
    (third_iff (by decide) (by decide)).mpr y⟩

theorem ten_fails {j : Nat} (hj : 16 ≤ j) (even : j%2 = 0) :
    let n := F j + 23
    3*10 < n ∧ Win 2 0 0 (n+8) 10 ∧ ¬ Win 2 6 6 n 10 := by
  obtain ⟨h,k,bad⟩ := eleven_sharp hj even
  refine ⟨h,?_,bad⟩
  rw [third_iff (by decide) (by omega),
    show F j + 23 + 8 - 10 = F j+23-10+8 by omega,
    (one_heap (first_of_pos (by omega))).iff_loss]
  exact k

end Workshop17.Nim
