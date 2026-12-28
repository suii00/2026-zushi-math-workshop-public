import SolitaireGain.Balanced

/-! Local operations underlying the open scheduling criterion. Inventory vectors
are integral. A move is its signed change, with no guards except the box. -/

namespace OpenFiring

variable {V : Type}
abbrev Stock (V : Type) := V → ℤ

def Fits (b s : Stock V) : Prop := ∀ i, 0 ≤ s i ∧ s i ≤ b i

def unitAt [DecidableEq V] (i : V) : Stock V := fun j => if j = i then 1 else 0

inductive Seq (b : Stock V) : Stock V → List (Stock V) → Stock V → Prop
  | nil {s} (hs : Fits b s) : Seq b s [] s
  | cons {s t l d} (hs : Fits b s) (tail : Seq b (s+d) l t) : Seq b s (d::l) t

variable {b s t d : Stock V} {w : List (Stock V)} {i : V}

theorem first (h : Seq b s w t) : Fits b s := by cases h <;> assumption
theorem last (h : Seq b s w t) : Fits b t := by
  induction h <;> assumption

lemma shift {z : Stock V} (h : Seq b s w t)
    (lo : 0 ≤ s i + z i) (hi : t i + z i ≤ b i)
    (zero : ∀ j, j ≠ i → z j = 0) (inc : ∀ a ∈ w, 0 ≤ a i) :
    Seq b (s+z) w (t+z) := by
  induction h with
  | @nil s hs =>
    refine .nil fun j => ?_
    by_cases je : j = i
    · subst j; exact ⟨lo, hi⟩
    · simpa [zero j je] using hs j
  | @cons s t l d hs h ih =>
    have hd := inc d (by simp)
    have hl : ∀ a ∈ l, 0 ≤ a i := fun a ha => inc a (by simp [ha])
    have next := ih (by simp only [Pi.add_apply]; omega) hi hl
    refine .cons (fun j => ?_) ?_
    · by_cases je : j = i
      · subst j
        have hh := (first next i).2
        simp only [Pi.add_apply] at *
        omega
      · simpa [zero j je] using hs j
    · rwa [add_right_comm]

variable [DecidableEq V]

/-- Cancel a supply with the first subsequent input, retaining the
    order and every intermediate bound of the shortened sequence. -/
theorem forward (start : Fits b s) (h : Seq b (s+unitAt i) w t)
    (inc : ∀ a ∈ w, 0 ≤ a i) (stop : Fits b (t+d)) (take : d i < 0) :
    Seq b s w (t-unitAt i) ∧ (t-unitAt i)+(d+unitAt i) = t+d ∧
      (d+unitAt i) i ≤ 0 := by
  have hs := start i
  have ht := last h i
  have hd := stop i
  simp only [Pi.add_apply] at hd
  have e : Seq b (s+unitAt i + -unitAt i) w (t + -unitAt i) :=
    shift (i := i) h (by simp; omega) (by simp [unitAt]; omega)
      (by intro j hj; simp [unitAt,hj]) inc
  exact ⟨by simpa [sub_eq_add_neg] using e, by ext j; simp only [Pi.add_apply, Pi.sub_apply]; omega,
    by simp [unitAt]; omega⟩

/-- If there is no later input, raise the interval after the preceding one.
    The endpoint has room because the supply was legal there. -/
theorem backward (h : Seq b (s+d) w t) (inc : ∀ a ∈ w, 0 ≤ a i)
    (stop : Fits b (t+unitAt i)) :
    Seq b (s+(d+unitAt i)) w (t+unitAt i) := by
  have hs := (first h i).1
  simp only [Pi.add_apply] at hs
  rw [← add_assoc]
  exact shift (i := i) h (by simp [unitAt]; omega) (stop i).2
    (by intro j hj; simp [unitAt,hj]) inc

/-- At an arbitrary new location the pair can always be restored. -/
theorem expand (start : Fits b s) (stop : Fits b (s+(d+unitAt i)))
    (take : d i < 0) (cap : -d i ≤ b i) :
    Seq b s [unitAt i,d] (s+(d+unitAt i)) ∨
    Seq b s [d,unitAt i] (s+(d+unitAt i)) := by
  by_cases room : s i < b i
  · left
    refine .cons start (.cons (fun j => ?_) ?_)
    · by_cases je : j = i
      · subst j
        have := start i
        simp [unitAt]; omega
      · simpa [unitAt,je] using start j
    · rw [add_right_comm, add_assoc]
      exact .nil stop
  · right
    refine .cons start (.cons (fun j => ?_) ?_)
    · by_cases je : j = i
      · subst j
        have := start i
        simp only [Pi.add_apply]
        omega
      · simpa [unitAt,je] using stop j
    · rw [add_assoc]
      exact .nil stop

#print axioms forward
#print axioms backward
#print axioms expand
end OpenFiring
