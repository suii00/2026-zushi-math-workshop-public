module

public import EdgeLoss.TreeWords

@[expose] public section

/-!
# Supplying a block along a path that must be full again

The shift by two makes the upper recurrence homogeneous, including
when the next request block is empty or consists entirely of R.
-/

namespace EdgeLoss.Routes

open TreeWords
open Nat (fib)

def restore (d : ℕ) (w : Word) : Word :=
  Nat.rec w (fun _ v => lift true true v) d

/-- A linear price at Fibonacci index i after d full-to-full lifts. -/
theorem restore_bound (w : Word) (d i : ℕ) :
    fib (i+1) * (pairs (restore d w) + 2) + fib i * (singles (restore d w) + 2) ≤
    fib (d+i+1) * (pairs w + 2) + fib (d+i) * (singles w + 2) := by
  induction d generalizing i with
  | zero => simp [restore]
  | succ d ih =>
    let v := restore d w
    have h₁ := (lift_bounds true true v).2.2
    simp [← count_length v] at h₁
    have h₂ : pairs (lift true true v) + 2 ≤ (pairs v + 2) + (singles v + 2) := by omega
    change fib (i+1) * (pairs (lift true true v) + 2) +
      fib i * (singles (lift true true v) + 2) ≤ _
    rw [(lift_bounds true true v).1]
    apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h₂) _)
    rw [show d+1+i = d+(i+1) by omega]
    specialize ih (i+1)
    apply le_trans _ ih
    change _ ≤ fib (i+2) * (pairs v + 2) + fib (i+1) * (singles v + 2)
    rw [Nat.fib_add_two]
    exact le_of_eq (by ring)

/-- Both supply budgets, for a single execution of the same word. -/
theorem prices (w : Word) (d : ℕ) :
    let v := restore d w
    3*pairs v + 2*singles v + 10 ≤ fib (d+4)*(pairs w+2) + fib (d+3)*(singles w+2) ∧
    5*pairs v + 3*singles v + 16 ≤ fib (d+5)*(pairs w+2) + fib (d+4)*(singles w+2) := by
  have a := restore_bound w d 3
  have b := restore_bound w d 4
  norm_num [show fib 3 = 2 by decide, show fib 4 = 3 by decide,
    show fib 5 = 5 by decide] at a b
  rw [show d+3+1 = d+4 by omega] at a
  rw [show d+4+1 = d+5 by omega] at b
  dsimp only
  omega

theorem preserve (w : Word) (d : ℕ) :
    outgoing (restore d w) ≤ outgoing w + d ∧ (Ready w → Ready (restore d w)) := by
  induction d with
  | zero => simp [restore]
  | succ d ih =>
    refine ⟨?_, fun h => (ih.2 h).lift true⟩
    have a := (lift_bounds true true (restore d w)).2.1
    change outgoing (lift true true (restore d w)) ≤ _
    simp at a
    omega

end EdgeLoss.Routes
