import BlockGame37

namespace PassNim.Counting.Five

/-- Four input literals concatenated, most significant first. -/
def word (a b c d : Bool) : Nat :=
  8 * a.toNat + 4 * b.toNat + 2 * c.toNat + d.toNat

theorem row_zero (a b c d e : Bool) :
    Losing true 0 (4 * word a b c d + 1) (4 * word b c d e + 2) ↔
      [a,b,c,d,e].count true % 5 = 0 := by
  rw [FixedRows.Blocks.game _ _ _ (by decide : 0 ≤ 37)]
  revert a b c d e
  decide +kernel

theorem row_one (a b c d e : Bool) :
    Losing true 1 (16 + word a b c d) (16 + word b c d e) ↔
      [a,b,c,d,e].count true % 5 = 0 := by
  rw [FixedRows.Blocks.game _ _ _ (by decide : 1 ≤ 37)]
  revert a b c d e
  decide +kernel

/-- The exceptional three-input parity test in row one. -/
theorem three_bit_parity (a b c : Bool) :
    Losing true 1 (2*a.toNat + c.toNat) (2*(!b).toNat + c.toNat) ↔
      [a,b,c].count true % 2 = 0 := by
  rw [FixedRows.Blocks.game _ _ _ (by decide : 1 ≤ 37)]
  revert a b c
  decide +kernel

abbrev evenQuery (a b c : Bool) : Prop :=
  Losing true 1 (2*a.toNat + c.toNat) (2*(!b).toNat + c.toNat)

/-- Nonadaptive row-one queries, followed by a Boolean decoder. -/
def parityQueries : List Bool → Prop
  | [] => True
  | [a] => evenQuery a false false
  | [a,b] => evenQuery a b false
  | a :: b :: c :: rest => evenQuery a b c ↔ parityQueries rest

def queryCount : List Bool → Nat
  | [] => 0
  | [_] => 1
  | [_, _] => 1
  | _ :: _ :: _ :: rest => 1 + queryCount rest

theorem parityQueries_iff : ∀ bits : List Bool, parityQueries bits ↔ bits.count true % 2 = 0
  | [] => by simp [parityQueries]
  | [a] => by
      rw [parityQueries, evenQuery, three_bit_parity]; cases a <;> decide
  | [a,b] => by
      rw [parityQueries, evenQuery, three_bit_parity]; cases a <;> cases b <;> decide
  | a :: b :: c :: rest => by
      rw [parityQueries, evenQuery, three_bit_parity, parityQueries_iff rest]
      cases a <;> cases b <;> cases c <;> simp <;> omega

theorem queryCount_eq : ∀ bits : List Bool, queryCount bits = (bits.length + 2) / 3
  | [] => by simp [queryCount]
  | [_] => by simp [queryCount]
  | [_, _] => by simp [queryCount]
  | _ :: _ :: _ :: rest => by
      rw [queryCount, queryCount_eq rest]
      simp only [List.length_cons]
      omega

#print axioms parityQueries_iff
#print axioms queryCount_eq
#print axioms three_bit_parity
#print axioms row_zero
#print axioms row_one
end PassNim.Counting.Five
