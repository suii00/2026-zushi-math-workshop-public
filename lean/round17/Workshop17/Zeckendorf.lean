/-
Problem 03. Nonconsecutive Fibonacci sums, their gaps and the stability
of the parent rule under bounded changes of position.

The displacement is represented by the difference p x - x in the
integers, with its comparisons written additively in the naturals.
-/
import Std

namespace Workshop17.Zeckendorf

def F : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => F n + F (n+1)

theorem fib_rec (j : Nat) : F (j+2) = F j + F (j+1) := by rw [F]

theorem fib_step (j : Nat) : F j ≤ F (j+1) := by
  cases j with
  | zero => decide
  | succ j => rw [fib_rec]; omega

theorem fib_mono {i j : Nat} (h : i ≤ j) : F i ≤ F j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (fib_step _)

theorem fib_pos {j : Nat} (hj : 1 ≤ j) : 0 < F j := by
  exact Nat.lt_of_lt_of_le (show 0 < F 1 by decide) (fib_mono hj)

theorem fib_strict {j : Nat} (hj : 2 ≤ j) : F j < F (j+1) := by
  have hp := fib_pos (j := j-1) (by omega)
  have hr := fib_rec (j-1)
  rw [show j-1+1=j by omega, show j-1+2=j+1 by omega] at hr
  omega

theorem fib_prev {j : Nat} (hj : 1 ≤ j) : F (j+1) = F (j-1) + F j := by
  have hr := fib_rec (j-1)
  rwa [show j-1+1=j by omega, show j-1+2=j+1 by omega] at hr

/-- Sums of distinct, nonconsecutive Fibonacci terms, all at indices ≥ k.
The empty sum is 0. Only k ≥ 2 is used in theorems concerning uniqueness. -/
inductive Z : Nat → Nat → Prop where
  | zero (k) : Z k 0
  | cons {k j t} (ge : k ≤ j) (tail : Z (j+2) t) : Z k (t + F j)

theorem Z.weaken {i j x : Nat} (h : Z j x) (le : i ≤ j) : Z i x := by
  cases h with
  | zero => exact .zero _
  | cons ge tail => exact .cons (Nat.le_trans le ge) tail

theorem Z.single {k j : Nat} (h : k ≤ j) : Z k (F j) := by
  simpa using Z.cons h (.zero (j+2))

theorem Z.minimal {k x : Nat} (h : Z k x) (pos : 0 < x) : F k ≤ x := by
  cases h with
  | zero => omega
  | cons ge tail => have := fib_mono ge; omega

theorem Z.split {k x : Nat} (h : Z k x) :
    Z (k+1) x ∨ ∃ t, Z (k+2) t ∧ x = t + F k := by
  cases h with
  | zero => exact .inl (.zero _)
  | @cons _ j t ge tail =>
    rcases Nat.eq_or_lt_of_le ge with eq | lt
    · subst j; exact .inr ⟨t,tail,rfl⟩
    · exact .inl (.cons lt tail)

/-- Simultaneous lower bounds. The extra parameter bounds how many
indices remain before F k exceeds the endpoint. -/
private theorem gaps_aux {k x y : Nat} (fuel : Nat) (hk : 2 ≤ k)
    (hy : Z k y) (lt : x < y) (bound : y < F k + fuel) :
    (Z k x → x + F (k-1) ≤ y) ∧ (Z (k+1) x → x + F k ≤ y) := by
  induction fuel generalizing k x y with
  | zero => have := hy.minimal (by omega); omega
  | succ fuel ih =>
    have b : y < F (k+1) + fuel := by have := fib_strict hk; omega
    have hk' : 2 ≤ k+1 := by omega
    have hr := fib_prev (j := k) (by omega)
    have hi : Z (k+1) x → x + F k ≤ y := by
      intro hx
      rcases hy.split with high | ⟨t, ht, rfl⟩
      · exact (ih hk' high lt b).1 hx
      · by_cases tx : t < x
        · have := (ih hk' hx tx (by omega)).2 ht
          omega
        · omega
    refine ⟨?_,hi⟩
    intro hx
    rcases hx.split with high | ⟨t, ht, rfl⟩
    · have := hi high
      have := fib_mono (i := k-1) (j := k) (by omega)
      omega
    · rcases hy.split with high | ⟨u, hu, rfl⟩
      · have := (ih (x := t) hk' high (by omega) b).2 ht
        omega
      · have := (ih (x := t) hk' (hu.weaken (by omega)) (by omega) (by omega)).2 ht
        omega

theorem gap {k x y : Nat} (hk : 2 ≤ k) (hx : Z k x) (hy : Z k y) (lt : x < y) :
    x + F (k-1) ≤ y :=
  (gaps_aux (y+1) hk hy lt (by omega)).1 hx

theorem gap_high {k x y : Nat} (hk : 2 ≤ k) (hx : Z (k+1) x) (hy : Z k y)
    (lt : x < y) : x + F k ≤ y :=
  (gaps_aux (y+1) hk hy lt (by omega)).2 hx

/-- x has least index j and remainder t. -/
structure First (x j t : Nat) : Prop where
  valid : 2 ≤ j
  tail : Z (j+2) t
  eq : x = t + F j

theorem Z.first {k x : Nat} (hk : 2 ≤ k) (hx : Z k x) (pos : 0 < x) :
    ∃ j t, k ≤ j ∧ First x j t := by
  cases hx with
  | zero => omega
  | @cons _ j t ge tail => exact ⟨j, t, ge, Nat.le_trans hk ge, tail, rfl⟩

theorem First.lt {x j t : Nat} (h : First x j t) : t < x := by
  have := h.eq
  have := fib_pos (j := j) (by have := h.valid; omega)
  omega

theorem First.mem {x j t : Nat} (h : First x j t) : Z j x := by
  rw [h.eq]
  exact .cons (Nat.le_refl _) h.tail

theorem First.upper {k x j t : Nat} (h : First x j t) (hx : Z k x) : k ≤ j := by
  by_cases le : k ≤ j
  · exact le
  have := gap_high (k := j+1) (by have := h.valid; omega)
    h.tail (hx.weaken (by omega)) h.lt
  have := fib_strict h.valid
  have := h.eq
  omega

theorem First.unique {x i j t u : Nat} (a : First x i t) (b : First x j u) :
    i = j ∧ t = u := by
  have : i = j := Nat.le_antisymm (b.upper a.mem) (a.upper b.mem)
  subst j
  have := a.eq
  have := b.eq
  omega

/-- Carrying a new digit through a block of alternating occupied indices
preserves its parity. In particular this produces an actual successor. -/
theorem carry {k x : Nat} (hk : 2 ≤ k) (hx : Z (k+1) x) :
    ∃ j t, First (x + F k) j t ∧ k ≤ j ∧ j % 2 = k % 2 := by
  induction x using Nat.strongRecOn generalizing k with
  | ind x ih =>
    rcases hx.split with hi | ⟨t, ht, he⟩
    · exact ⟨k, x, ⟨hk, hi, rfl⟩, Nat.le_refl _, rfl⟩
    · have hp := fib_pos (j := k+1) (by omega)
      obtain ⟨j,u,hj,hle,hpar⟩ := ih t (by omega) (k := k+2) (by omega) ht
      have eq : x + F k = t + F (k+2) := by rw [fib_rec]; omega
      rw [eq]
      exact ⟨j,u,hj,by omega,by omega⟩

/-- y is the immediate successor of x in Z k. -/
def Next (k x y : Nat) : Prop :=
  Z k x ∧ Z k y ∧ x < y ∧ ∀ z, Z k z → x < z → y ≤ z

theorem next_high {k x : Nat} (hk : 2 ≤ k) (hx : Z (k+1) x) :
    Next k x (x + F k) ∧
    ∃ j t, First (x + F k) j t ∧ k ≤ j ∧ j % 2 = k % 2 := by
  obtain ⟨j, t, hj, ge, par⟩ := carry hk hx
  have hp := fib_pos (j := k) (by omega)
  exact ⟨⟨hx.weaken (by omega), hj.mem.weaken ge, by omega,
          fun _ hz lt => gap_high hk hx hz lt⟩, j,t,hj,ge,par⟩

theorem next_low {k x t : Nat} (h : First x k t) :
    Next k x (x + F (k-1)) ∧
    ∃ j u, First (x + F (k-1)) j u ∧ k+1 ≤ j ∧ j % 2 = (k+1) % 2 := by
  have hk := h.valid
  obtain ⟨j, u, hj, ge, par⟩ := carry (k := k+1) (by omega) h.tail
  have hp := fib_pos (j := k-1) (by omega)
  have eq : t + F (k+1) = x + F (k-1) := by
    rw [fib_prev (by omega : 1 ≤ k), h.eq]; omega
  rw [eq] at hj
  exact ⟨⟨h.mem,hj.mem.weaken (by omega), by omega,fun _ hz lt => gap hk h.mem hz lt⟩,
          j,u,hj,ge,par⟩

/-- Every nonnegative integer has a Zeckendorf expansion. Uniqueness of
the least digit and remainder is First.unique. -/
theorem all_Z (n : Nat) : Z 2 n := by
  induction n with
  | zero => exact .zero _
  | succ n ih =>
    rcases ih.split with high | ⟨t, ht, eq⟩
    · have := (next_high (k := 2) (by decide) high).1.2.1
      rwa [show F 2 = 1 by decide] at this
    · have := (next_low (x := n) (k := 2) (t := t) ⟨by decide, ht, eq⟩).1.2.1
      rwa [show F (2-1) = 1 by decide] at this


private theorem exists_digit (x : Nat) (hx : 0 < x) :
    ∃ d : Nat × Nat, First x d.1 d.2 := by
  obtain ⟨j,t,_,a⟩ := Z.first (by decide) (all_Z x) hx
  exact ⟨(j,t),a⟩

noncomputable def digit (x : Nat) : Nat × Nat :=
  if h : 0 < x then Classical.choose (exists_digit x h) else (0,0)

noncomputable def index (x : Nat) := (digit x).1
noncomputable def parent (x : Nat) := (digit x).2

theorem first_of_pos {x : Nat} (hx : 0 < x) : First x (index x) (parent x) := by
  unfold index parent digit
  rw [dite_eq_left hx]
  exact Classical.choose_spec (exists_digit x hx)

theorem First.index_eq {x j t : Nat} (h : First x j t) : index x = j :=
  ((first_of_pos (x := x) (by have := h.lt; omega)).unique h).1

theorem First.parent_eq {x j t : Nat} (h : First x j t) : parent x = t :=
  ((first_of_pos (x := x) (by have := h.lt; omega)).unique h).2

theorem First.single {j : Nat} (hj : 2 ≤ j) : First (F j) j 0 :=
  ⟨hj,.zero _,by omega⟩

theorem parent_mem {k x : Nat} (hx : Z k x) (xp : 0 < x) : Z k (parent x) := by
  have a := first_of_pos xp
  exact a.tail.weaken (by have := a.upper hx; omega)

/-- A candidate between x and its parent necessarily has a lower digit. -/
theorem intermediate_index {x y : Nat} (hy : parent x < y) (lt : y < x) :
    index y < index x := by
  have a := first_of_pos (x := x) (by omega)
  have b := first_of_pos (x := y) (by omega)
  by_cases h : index y < index x
  · exact h
  have := gap_high a.valid (a.tail.weaken (by omega)) (b.mem.weaken (by omega)) hy
  have := a.eq
  omega

/-- Maximal variation of the displacement p x − x on Z k is at most D.
Quantifying over both orders gives both inequalities without signed casts. -/
def Spread (k D : Nat) (p : Nat → Nat) : Prop :=
  ∀ ⦃x y⦄, Z k x → Z k y → p x + y ≤ p y + x + D

def Increasing (k : Nat) (p : Nat → Nat) : Prop :=
  ∀ ⦃x y⦄, Z k x → Z k y → x < y → p x < p y

theorem increasing_of_spread {k D : Nat} {p : Nat → Nat} (hk : 2 ≤ k)
    (hd : D < F (k-1)) (sp : Spread k D p) : Increasing k p := by
  intro x y hx hy lt
  have := gap hk hx hy lt
  have := sp hx hy
  omega

/-- At the target p y the threshold is infinity if y = 0, otherwise it
is p y − p (parent y). This predicate is the strict test in (1). -/
def PeakWin (p : Nat → Nat) (x y : Nat) : Prop :=
  p y < p x ∧ (y = 0 ∨ 2 * (p x - p y) < p y - p (parent y))

def ParentRule (k : Nat) (p : Nat → Nat) : Prop :=
  Increasing k p ∧ ∀ ⦃x⦄, Z k x → 0 < x →
    PeakWin p x (parent x) ∧
    ∀ ⦃y⦄, Z k y → PeakWin p x y → p y ≤ p (parent x)

theorem fib_earlier {j : Nat} (hj : 4 ≤ j) :
    2 * F (j-1) = F j + F (j-3) := by
  have a := fib_rec (j-3)
  have b := fib_rec (j-2)
  rw [show j-3+1 = j-2 by omega, show j-3+2 = j-1 by omega] at a
  rw [show j-2+1 = j-1 by omega, show j-2+2 = j by omega] at b
  omega

theorem fib_later {j : Nat} (hj : 1 ≤ j) :
    F (j+2) = 2 * F j + F (j-1) := by
  have a := fib_prev hj
  rw [fib_rec]
  omega

theorem fib_margin {k : Nat} (hk : 5 ≤ k) : F (k-3) < F (k-1) := by
  have lt := fib_strict (j := k-3) (by omega)
  exact Nat.lt_of_lt_of_le lt (fib_mono (by omega))

theorem peak_win_parent {k D x : Nat} {p : Nat → Nat} (hk : 5 ≤ k)
    (hd : 3 * D ≤ F (k-3)) (sp : Spread k D p) (hx : Z k x) (pos : 0 < x) :
    PeakWin p x (parent x) := by
  have a := first_of_pos pos
  have j := a.upper hx
  have hpar := parent_mem hx pos
  have lm := fib_margin hk
  refine ⟨increasing_of_spread (by omega) (by omega) sp hpar hx a.lt, ?_⟩
  by_cases hz : parent x = 0
  · exact .inl hz
  right
  have b := first_of_pos (x := parent x) (by omega)
  have hpp := parent_mem hpar (by omega)
  have hf := fib_mono (b.upper a.tail)
  have ff := fib_later (j := index x) (by omega)
  have fm := fib_mono (i := k-1) (j := index x - 1) (by omega)
  have := a.eq
  have := b.eq
  have := sp hx hpar
  have := sp hpp hpar
  omega

theorem peak_no_nearer {k D x y : Nat} {p : Nat → Nat} (hk : 5 ≤ k)
    (hd : 3 * D ≤ F (k-3)) (sp : Spread k D p)
    (hx : Z k x) (hy : Z k y) (lower : parent x < y) (upper : y < x) :
    p y - p (parent y) ≤ 2 * (p x - p y) := by
  have a := first_of_pos (x := x) (by omega)
  have b := first_of_pos (x := y) (by omega)
  have j := b.upper hy
  have i := intermediate_index lower upper
  have hp := parent_mem hy (by omega)
  have := gap b.valid b.mem (a.mem.weaken (by omega)) upper
  have := fib_earlier (j := index y) (by omega)
  have := fib_mono (i := k-3) (j := index y - 3) (by omega)
  have := b.eq
  have := sp hy hp
  have := sp hy hx
  omega

/-- The stability theorem, including the case of equality. -/
theorem stability {k D : Nat} {p : Nat → Nat} (hk : 5 ≤ k)
    (hd : 3 * D ≤ F (k-3)) (sp : Spread k D p) : ParentRule k p := by
  have := fib_margin hk
  have inc := increasing_of_spread (by omega) (by omega) sp
  refine ⟨inc, ?_⟩
  intro x hx pos
  refine ⟨peak_win_parent hk hd sp hx pos, ?_⟩
  intro y hy win
  have hpar := parent_mem hx pos
  by_cases h : p y ≤ p (parent x)
  · exact h
  have upper : y < x := by
    by_cases lt : x < y
    · have := inc hx hy lt; have := win.1; omega
    · by_cases eq : x = y
      · subst y; have := win.1; omega
      · omega
  have lower : parent x < y := by
    by_cases lt : y < parent x
    · have := inc hy hpar lt; omega
    · by_cases eq : y = parent x
      · rw [eq] at h; omega
      · omega
  have := peak_no_nearer hk hd sp hx hy lower upper
  rcases win.2 with hz | gt <;> omega


/-- The obstruction is already visible on two consecutive Fibonacci
numbers. Only F k is moved, all other points keep their coordinates. -/
def bump (k d x : Nat) : Nat := if x = F k then x+d else x

theorem bump_spread {k d D : Nat} (le : d ≤ D) : Spread k D (bump k d) := by
  intro x y _ _
  unfold bump
  split <;> split <;> omega

theorem bump_breaks {k d : Nat} (hk : 5 ≤ k)
    (lower : F (k-3) < 3*d) (upper : d < F (k-1)) :
    ¬ ParentRule k (bump k d) := by
  intro rule
  have hx : Z k (F (k+1)) := .single (by omega)
  have hy : Z k (F k) := .single (Nat.le_refl _)
  have hp := fib_pos (j := k) (by omega)
  have ht := fib_strict (j := k) (by omega)
  have he := fib_earlier (j := k) (by omega)
  have hf := fib_prev (j := k) (by omega)
  have atZero : bump k d 0 = 0 := ite_eq_right (by omega)
  have atY : bump k d (F k) = F k + d := ite_eq_left rfl
  have atX : bump k d (F (k+1)) = F (k+1) := ite_eq_right (by omega)
  have win : PeakWin (bump k d) (F (k+1)) (F k) := by
    unfold PeakWin
    rw [(First.single (j := k) (by omega)).parent_eq, atZero, atX, atY]
    omega
  have := (rule.2 hx (by omega)).2 hy win
  rw [(First.single (j := k+1) (by omega)).parent_eq, atY, atZero] at this
  omega

theorem sharp_counterexample {k D : Nat} (hk : 5 ≤ k) (hd : F (k-3) < 3*D) :
    ∃ p, Spread k D p ∧ Increasing k p ∧ ¬ ParentRule k p := by
  let d := min D (F (k-3))
  have hp := fib_pos (j := k-3) (by omega)
  have := fib_margin hk
  have dl : d < F (k-1) := by unfold d; omega
  refine ⟨bump k d, bump_spread (by unfold d; omega),
          increasing_of_spread (by omega) dl (bump_spread (Nat.le_refl _)), ?_⟩
  exact bump_breaks hk (by unfold d; omega) dl

/-- Necessary and sufficient bound, uniform over all displacements. -/
theorem stability_iff {k D : Nat} (hk : 5 ≤ k) :
    (∀ p, Spread k D p → ParentRule k p) ↔ 3*D ≤ F (k-3) := by
  refine ⟨?_, fun hd _ sp => stability hk hd sp⟩
  intro good
  by_cases ok : 3*D ≤ F (k-3)
  · exact ok
  obtain ⟨p, sp, _, bad⟩ := sharp_counterexample hk (D := D) (by omega)
  exact False.elim (bad (good p sp))

theorem stability14 {p : Nat → Nat} (sp : Spread 14 17 p) : ParentRule 14 p :=
  stability (by decide) (by decide) sp

theorem stability14_iff (D : Nat) :
    (∀ p, Spread 14 D p → ParentRule 14 p) ↔ D ≤ 29 := by
  rw [stability_iff (by decide : 5 ≤ 14)]
  rw [show F (14-3) = 89 by decide]
  omega

end Workshop17.Zeckendorf
