import Workshop17.OneHeap
import Workshop17.Reflection
import Workshop17.Data
import Workshop17.ZeckendorfBridge

namespace Workshop17.Nim

open Workshop17.Zeckendorf

theorem least_of_win {a b n d : Nat} (w : Win 2 a b n d) : ∃ v, Least a b n v := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases e : ∃ u, u < d ∧ Win 2 a b n u
    · obtain ⟨u,lt,win⟩ := e
      exact ih u lt win
    · exact ⟨d,w,fun u win => Nat.le_of_not_gt fun lt => e ⟨u,lt,win⟩⟩

theorem equal_has_least {n : Nat} (a : Nat) (p : 0 < n) : ∃ v, Least a a n v :=
  least_of_win (jump (equal_zero (by decide) a) p)

private def compareTile (a : Nat) (t : Tile) := every (fun u =>
  let v := dataTable a a t u
  let z := dataTable 0 0 t u
  decide ((v = 0 ↔ z = 0) ∧ v ≤ z ∧ z ≤ v+1)) (width t)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem comparisonOK : every (fun a =>
    compareTile a .P && compareTile a .S && compareTile a .O && compareTile a .E) 6 = true := by
  decide +kernel

private theorem small_position {a : Nat} (ha : a < 6) : position a a = position 0 0 := by
  have h : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem small_cell {a : Nat} (ha : a < 6) (t : Tile) (u : Nat) (hu : u < width t) :
    let v := dataTable a a t u
    let z := dataTable 0 0 t u
    (v = 0 ↔ z = 0) ∧ v ≤ z ∧ z ≤ v+1 := by
  have h := every_iff.mp comparisonOK a ha
  simp only [Bool.and_eq_true] at h
  have e : compareTile a t = true := by
    cases t
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  exact of_decide_eq_true (every_iff.mp e u hu)

/-- All five smaller positive equal pairs can only decrease the one-heap
threshold, and then by at most one. The cap version includes the empty heap. -/
theorem small_bounds (cert : Certificate dataTable active position)
    {a : Nat} (ha : a < 6) (n r : Nat) :
    (Lose 2 a a n r → Lose 2 0 0 n r) ∧
    (Lose 2 0 0 n (r+1) → Lose 2 a a n r) := by
  obtain ⟨x,c⟩ := covering n
  have h := small_cell ha (kind x) (n-start x) c.offset
  simp only [cert.classification (a := a) (b := a) (by omega) (by omega),
    cert.classification (a := 0) (b := 0) (by decide) (by decide),pred_iff c,
    Entry,small_position ha,h.1]
  by_cases z : dataTable 0 0 (kind x) (n-start x) = 0
  · simp only [z, ite_true]; omega
  · simp only [z, ite_false]; omega

theorem small_least (cert : Certificate dataTable active position)
    {a n v z : Nat} (ha : a < 6) (g : Least a a n v) (h : Least 0 0 n z) :
    v ≤ z ∧ z ≤ v+1 := by
  have e := small_bounds cert ha n z
  have f := small_bounds cert ha n v
  simp only [g.iff_loss, h.iff_loss] at e
  simp only [g.iff_loss, h.iff_loss] at f
  omega

/-- Removing a lower Fibonacci term of the same parity leaves a sum whose
indices start no lower than the following index. -/
theorem fib_sub_mem {i j : Nat} (le : i ≤ j) (par : j%2 = i%2) :
    Z (i+1) (F j - F i) := by
  generalize hs : j-i = s
  induction s using Nat.strongRecOn generalizing i with
  | ind s ih =>
    by_cases eq : i = j
    · subst i; rw [Nat.sub_self]; exact .zero _
    have h := ih (j-(i+2)) (by omega) (i := i+2) (by omega) (by omega) (by omega)
    have m := fib_mono (i := i+2) (j := j) (by omega)
    rw [fib_rec] at m h
    rw [show F j - F i = (F j - (F i+F (i+1))) + F (i+1) by omega]
    exact .cons (Nat.le_refl _) h

theorem one_shift {j : Nat} (hj : 14 ≤ j) :
    Least 0 0 (F j - 8) (if j%2 = 0 then 13 else 5) := by
  split
  next h =>
    have m := fib_mono (i := 8) (j := j) (by omega)
    have t := fib_sub_mem (i := 8) (j := j) (by omega) (by omega)
    have f : First (F j-8) 7 (F j - F 8) := by
      refine ⟨by decide, t, ?_⟩
      rw [show F 8 = 21 by decide] at m ⊢
      rw [show F 7 = 13 by decide]; omega
    exact one_heap f
  next h =>
    have m := fib_mono (i := 7) (j := j) (by omega)
    have t := fib_sub_mem (i := 7) (j := j) (by omega) (by omega)
    have f : First (F j-8) 5 (F j - F 7) := by
      refine ⟨by decide, t.weaken (by decide), ?_⟩
      rw [show F 7 = 13 by decide] at m ⊢
      rw [show F 5 = 5 by decide]; omega
    exact one_heap f

end Workshop17.Nim
