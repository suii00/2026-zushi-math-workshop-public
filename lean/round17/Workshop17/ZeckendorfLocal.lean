/-
Finite interface to Problem 03, Sections 3–5. A table entry of zero
stands for a variable peak (including infinity on the initial tile).
Rows use both orders of the two fixed heaps, avoiding a sorting lemma.
-/
import Workshop17.ZeckendorfTiles

namespace Workshop17.Zeckendorf

open Tile

abbrev Table := Nat → Nat → Tile → Nat → Nat

/-- The left tile is a dummy P when the right tile is P. -/
def window (l t : Tile) : Prop := Edge l t ∨ (l = P ∧ t = P)

def room (l t : Tile) : Nat := if t = P then 0 else width l

/-- Backward jump within a pair of adjacent tables. -/
def target (l t : Tile) (u d : Nat) : Tile × Nat :=
  if d ≤ u then (t,u-d) else (l,width l + u - d)

/-- Every assignment consistent with Section 5.2 beats this cap. -/
def certain (t : Tile) (v r : Nat) : Prop :=
  if v = 0 then t = P ∨ r < (if t = S then 360 else 593) else r < v

/-- Some assignment consistent with Section 5.2 beats this cap. -/
def possible (t : Tile) (v r : Nat) : Prop :=
  if v = 0 then t ≠ S ∨ r < 394 else r < v

/-- Any of the three moves guaranteed to win at size d. -/
def guaranteed (T : Table) (l t : Tile) (a b u d : Nat) : Prop :=
  (d ≤ a ∧ certain t (T (a-d) b t u) (2*d)) ∨
  (d ≤ b ∧ certain t (T a (b-d) t u) (2*d)) ∨
  (d ≤ room l t + u ∧
    certain (target l t u d).1 (T a b (target l t u d).1 (target l t u d).2) (2*d))

/-- A possible win in the finite inspection. Same-row peak-to-peak
jumps are omitted only when the source is itself a peak. -/
def threat (T : Table) (l t : Tile) (a b u d : Nat) : Prop :=
  (d ≤ a ∧ possible t (T (a-d) b t u) (2*d)) ∨
  (d ≤ b ∧ possible t (T a (b-d) t u) (2*d)) ∨
  (d ≤ room l t + u ∧
    (T a b t u ≠ 0 ∨ T a b (target l t u d).1 (target l t u d).2 ≠ 0) ∧
    possible (target l t u d).1 (T a b (target l t u d).1 (target l t u d).2) (2*d))

/-- Per-cell finite check. At the initial tile, the physical left edge
truncates the search. A side move may be larger than u there. -/
def Checked (T : Table) (l t : Tile) (a b u : Nat) : Prop :=
  let v := T a b t u
  let m := if v = 0 then 127 else v
  v ≤ 256 ∧ (t = P ∨ m ≤ width l + u) ∧
    (v ≠ 0 → guaranteed T l t a b u v) ∧
    ∀ d, 0 < d → d ≤ m → (v = 0 ∨ d < v) → ¬ threat T l t a b u d

/-- Row metadata are the local coordinates of the peak and whether the
row has any peak at all. In (3,4), 'on' is false. -/
structure Certificate (T : Table) (on : Nat → Nat → Bool) (pos : Nat → Nat → Tile → Nat) : Prop where
  valid : ∀ a b, a ≤ 6 → b ≤ 6 → Admissible (pos a b)
  pattern : ∀ a b, a ≤ 6 → b ≤ 6 → ∀ t u, u < width t →
    (T a b t u = 0 ↔ on a b = true ∧ pos a b t = u)
  cells : ∀ a b, a ≤ 6 → b ≤ 6 → ∀ l t, window l t → ∀ u, u < width t → Checked T l t a b u

end Workshop17.Zeckendorf
