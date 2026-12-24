import GameCounting225

namespace PassNim.Counting.Joint

/-- Positive and complemented input literals in the 60-bit digit. -/
def lane : Fin 26 → Nat × Nat := ![
  (1, 0),
  (36028797018963976, 0),
  (8589934592, 16),
  (32, 256),
  (2251799813685376, 0),
  (512, 65536),
  (140737488357376, 0),
  (137438953472, 4096),
  (8192, 16777216),
  (8796093054976, 0),
  (131072, 4294967296),
  (549756338176, 0),
  (2199023255552, 1048576),
  (2097152, 1099511627776),
  (34368126976, 0),
  (33554432, 281474976710656),
  (2281701376, 0),
  (35184372088832, 268435456),
  (536870912, 72057594037927936),
  (562949953421312, 68719476736),
  (9007199254740992, 17592186044416),
  (144115188075855872, 4503599627370496),
  (594475150812905476, 0),
  (4211776, 0),
  (276019019776, 0),
  (1200683877400576, 0)]

abbrev Column := Fin 26 → Bool

def digit (b : Column) : Nat := ∑ i, if b i then (lane i).1 else (lane i).2
def weight (b : Column) : Nat := ∑ i, if b i then 1 else 0

private theorem offset : (∑ i, (lane i).2) % 225 = 14 := by decide +kernel

private theorem lane_step : ∀ i, (lane i).1 ≡ (lane i).2 + 1 [MOD 225] := by
  decide +kernel

/-- No position is used by both literals of a variable or by different variables. -/
theorem lane_disjoint :
    (∀ i, (lane i).1 &&& (lane i).2 = 0) ∧
    (∀ i j, i ≠ j → ((lane i).1 ||| (lane i).2) &&& ((lane j).1 ||| (lane j).2) = 0) := by
  decide +kernel

theorem digit_width (b : Column) : digit b < 2^60 := by
  calc
    digit b ≤ ∑ i, ((lane i).1 + (lane i).2) := by
      apply Finset.sum_le_sum
      intro i _
      split <;> omega
    _ < 2^60 := by decide +kernel

theorem digit_mod (b : Column) : digit b ≡ 14 + weight b [MOD 225] := by
  have each (i : Fin 26) : (if b i then (lane i).1 else (lane i).2) ≡
      (lane i).2 + (if b i then 1 else 0) [MOD 225] := by
    cases b i <;> simp [lane_step, Nat.ModEq.refl]
  have subtotal (s : Finset (Fin 26)) :
      (∑ i ∈ s, if b i then (lane i).1 else (lane i).2) ≡
      (∑ i ∈ s, ((lane i).2 + (if b i then 1 else 0))) [MOD 225] := by
    induction s using Finset.induction_on with
    | empty => simp [Nat.ModEq.refl]
    | @insert i t hi ih => simpa [Finset.sum_insert, hi] using (each i).add ih
  have h := subtotal Finset.univ
  rw [Finset.sum_add_distrib] at h
  exact h.trans ((show (∑ i, (lane i).2) ≡ 14 [MOD 225] from offset).add_right _)

/-- Append the high-to-low input columns to the fixed prefix. -/
def append (seed : Nat) : List Column → Nat
  | [] => seed
  | b :: rest => append (2^60 * seed + digit b) rest

theorem append_mod (seed : Nat) (cols : List Column) : append seed cols ≡
    seed + 14 * cols.length + (cols.map weight).sum [MOD 225] := by
  induction cols generalizing seed with
  | nil => simp [append, Nat.ModEq.refl]
  | cons b rest ih =>
    have h := (show 2^60 ≡ 1 [MOD 225] by decide).mul_right seed
    rw [Nat.one_mul] at h
    have step := (h.add (digit_mod b)).add_right (14 * rest.length)
    have total := (ih (2^60 * seed + digit b)).trans (step.add_right (rest.map weight).sum)
    simpa [append, Nat.mul_add, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using total

private theorem append_large (seed : Nat) (cols : List Column) : seed ≤ append seed cols := by
  induction cols generalizing seed with
  | nil => rfl
  | cons b rest ih =>
    apply Nat.le_trans _ (ih (2^60 * seed + digit b))
    exact Nat.le_trans (Nat.le_mul_of_pos_left seed (by decide : 0 < 2^60)) (Nat.le_add_right _ _)

def jointY (cols : List Column) := append (675 + (6 + 211 * cols.length) % 225) cols

/-- A single sorted position for any number of 26-bit columns, including zero. -/
theorem game_joint225 (cols : List Column) :
    Losing true 37 (1024*jointY cols+11) (1024*jointY cols+29) ↔
      (cols.map weight).sum % 225 = 0 := by
  have large := append_large (675 + (6 + 211 * cols.length) % 225) cols
  rw [FixedRows.Blocks.row37_mod225 _ (by unfold jointY; omega)]
  have h := append_mod (675 + (6 + 211 * cols.length) % 225) cols
  change jointY cols % 225 = _ at h
  omega

#print axioms digit_width
#print axioms lane_disjoint
#print axioms game_joint225
end PassNim.Counting.Joint
