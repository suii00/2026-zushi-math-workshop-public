import Workshop17.ZeckendorfLocal

/-! Reflection for finite tile checks. Every Boolean test below has a logical
specification used to turn its kernel evaluation into a Certificate. -/
namespace Workshop17.Zeckendorf
open Tile

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => p i && every p i

theorem every_iff {p : Nat → Bool} {n : Nat} :
    every p n = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Bool.and_eq_true, ih]
    constructor
    · intro h i hi
      by_cases eq : i = n
      · exact eq.symm ▸ h.1
      · exact h.2 i (by omega)
    · intro h; exact ⟨h n (by omega),fun i hi => h i (by omega)⟩

instance (t : Tile) (v r : Nat) : Decidable (certain t v r) := by
  unfold certain; infer_instance
instance (t : Tile) (v r : Nat) : Decidable (possible t v r) := by
  unfold possible; infer_instance
instance (T : Table) (l t : Tile) (a b u d : Nat) :
    Decidable (guaranteed T l t a b u d) := by unfold guaranteed; infer_instance
instance (T : Table) (l t : Tile) (a b u d : Nat) :
    Decidable (threat T l t a b u d) := by unfold threat; infer_instance

def cellOK (T : Table) (l t : Tile) (a b u : Nat) : Bool :=
  let v := T a b t u
  let m := if v = 0 then 127 else v
  decide (v ≤ 256 ∧ (t = P ∨ m ≤ width l + u) ∧
    (v ≠ 0 → guaranteed T l t a b u v)) &&
    every (fun i => decide (¬ threat T l t a b u (i+1))) (if v = 0 then 127 else v-1)

theorem checked_of_ok {T : Table} {l t : Tile} {a b u : Nat}
    (h : cellOK T l t a b u = true) : Checked T l t a b u := by
  simp only [cellOK,Bool.and_eq_true,decide_eq_true_eq,every_iff] at h
  refine ⟨h.1.1,h.1.2.1,h.1.2.2,?_⟩
  intro d dp le short
  cases d with
  | zero => omega
  | succ i =>
    apply h.2 i
    split <;> (split at le <;> omega)

def tileOK (T : Table) (on : Nat → Nat → Bool) (pos : Nat → Nat → Tile → Nat)
    (a b : Nat) (l t : Tile) : Bool :=
  every (fun u => decide (T a b t u = 0 ↔ on a b = true ∧ pos a b t = u) &&
       cellOK T l t a b u) (width t)

def rowOK (T : Table) (on : Nat → Nat → Bool) (pos : Nat → Nat → Tile → Nat)
    (a b : Nat) : Bool :=
  let ok := tileOK T on pos a b
  ok P P && ok P S && ok S O && ok O S && ok O E && ok E S

theorem of_row {T : Table} {on : Nat → Nat → Bool} {pos : Nat → Nat → Tile → Nat}
    {a b : Nat} (h : rowOK T on pos a b = true) (l t : Tile) (hw : window l t)
    (u : Nat) (hu : u < width t) :
    (T a b t u = 0 ↔ on a b = true ∧ pos a b t = u) ∧ Checked T l t a b u := by
  have ht : tileOK T on pos a b l t = true := by
    simp only [rowOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨pp,ps⟩,so⟩,os⟩,oe⟩,es⟩ := h
    cases l <;> cases t <;> simp [window, Edge] at hw
    · exact pp
    · exact ps
    · exact so
    · exact os
    · exact oe
    · exact es
  have g := every_iff.mp ht u hu
  simp only [Bool.and_eq_true,decide_eq_true_eq] at g
  exact ⟨g.1,checked_of_ok g.2⟩

theorem left_exists (t : Tile) : ∃ l, window l t := by
  cases t
  · exact ⟨P, .inr ⟨rfl,rfl⟩⟩
  · exact ⟨P, .inl trivial⟩
  · exact ⟨S, .inl trivial⟩
  · exact ⟨O, .inl trivial⟩

end Workshop17.Zeckendorf
