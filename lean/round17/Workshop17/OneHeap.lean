import Workshop17.Fibonacci
import Workshop17.Zeckendorf

namespace Workshop17.Nim
open Workshop17.Zeckendorf

/-- The minimum winning take. -/
def Least (a b n d : Nat) : Prop :=
  Win 2 a b n d ∧ ∀ e, Win 2 a b n e → d ≤ e

theorem Least.iff_loss {a b n d : Nat} (g : Least a b n d) (r : Nat) :
    Lose 2 a b n r ↔ r < d := by
  rw [lose_iff]
  exact ⟨fun h => Nat.lt_of_not_ge fun le => h d le g.1,
    fun lt e le w => by have := g.2 e w; omega⟩

/-- One heap has threshold the smallest digit of its Zeckendorf expansion. -/
theorem one_heap {n j t : Nat} (f : First n j t) : Least 0 0 n (F j) := by
  induction n using Nat.strongRecOn generalizing j t with
  | ind n ih =>
    have jt := f.valid
    have eql := f.eq
    have lt := f.lt
    constructor
    · refine ⟨by omega, .inr (.inr ⟨by omega, ?_⟩)⟩
      rw [show n-F j = t by omega]
      by_cases et : t = 0
      · subst t; exact (equal_zero (by decide) 0).lose
      obtain ⟨i,u,hi,h⟩ := Z.first (by omega) f.tail (by omega)
      apply ((ih t lt h).iff_loss _).mpr
      have le := fib_mono hi
      have hp := fib_pos (j := j-1) (by omega)
      rw [fib_later (by omega)] at le
      omega
    · intro e w
      have ep := w.1
      have ⟨_,l⟩ := third w (by omega)
      apply Nat.le_of_not_gt
      intro small
      have h : t < n-e := by omega
      have g := first_of_pos (x := n-e) (by omega)
      have ilt := intermediate_index (x := n) (y := n-e)
        (by rw [f.parent_eq]; exact h) (by omega)
      rw [f.index_eq] at ilt
      have le := Zeckendorf.gap g.valid g.mem (f.mem.weaken (by omega)) (by omega)
      have limit := ((ih (n-e) (by omega) g).iff_loss _).mp l
      let i := index (n-e)
      have vi : 2 ≤ i := g.valid
      have reci := fib_rec (i-2)
      have m := fib_mono (i := i-2) (j := i-1) (by omega)
      rw [show i-2+2 = i by omega, show i-2+1 = i-1 by omega] at reci
      change 2 * e < F i at limit
      change n-e + F (i-1) ≤ n at le
      omega

theorem fibonacci_sole {j : Nat} (hj : 2 ≤ j) : Sole 2 0 0 (F j) (F j) := by
  have g := one_heap (First.single hj)
  refine ⟨g.1,fun d w => ?_⟩
  have dp := w.1
  have := (third w (by omega)).1
  have := g.2 d w
  omega

theorem one_369 : Least 0 0 369 13 := by
  have f : First 369 7 356 :=
    ⟨by decide, by
      have m := Z.cons (show 9 ≤ 9 by decide)
        (Z.cons (show 11 ≤ 11 by decide) (Z.single (show 13 ≤ 13 by decide)))
      exact m, by decide⟩
  exact one_heap f

theorem one_377 : Sole 2 0 0 377 377 :=
  fibonacci_sole (j := 14) (by decide)

/-- A jump-only position produces a whole interval of winning moves behind it. -/
theorem from_sole {a n d : Nat} (h : Sole 2 a a n n) (p : 0 < d) (l : 2*d < n) :
    Win 2 a a (n+d) d := by
  refine ⟨p,.inr (.inr ⟨by omega, ?_⟩)⟩
  rw [Nat.add_sub_cancel]
  apply lose_iff.mpr
  intro e le w
  have := h.2 e w
  omega

/-- The 1/3 bound for all non-total winning moves is sharp.
For arbitrarily large d, one can win by taking d out of 3d+1 or 3d+2. -/
theorem gap_sharp (B : Nat) :
    ∃ d n, B < d ∧ 3*d < n ∧ n ≤ 3*d+2 ∧ Win 2 0 0 n d := by
  have grow : ∀ i : Nat, i+1 ≤ F (i+2) := by
    intro i
    induction i with
    | zero => decide
    | succ i ih => exact Nat.lt_of_le_of_lt ih (fib_strict (by omega))
  let j := 2*B + 2 + 2
  have big : 2*B+3 ≤ F j := grow (2*B+2)
  let d := (F j-1)/2
  refine ⟨d, F j+d, ?_, ?_, ?_, from_sole (fibonacci_sole (j := j) ?_) ?_ ?_⟩ <;>
    unfold d j at * <;> omega

end Workshop17.Nim
