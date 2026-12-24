import CountingProjection
import PassRowQueries

namespace PassNim.Counting

/-- One pass-Nim position computes divisibility of the input weight by 15. -/
theorem game_mod15 (bits : List Bool) :
    Losing true 27 (32*high15 bits+5) (32*high15 bits+18) ↔ bits.count true % 15 = 0 :=
  projection15 (Losing true) FixedRows.row27_mod15 bits

theorem game_mod5 (bits : List Bool) :
    Losing true 10 (16*high5 bits) (16*high5 bits+5) ↔ bits.count true % 5 = 0 :=
  projection5 (Losing true) FixedRows.row10_mod5 bits

/-- The first row with an odd period already computes MOD5 using two positions. -/
theorem game_mod5_at9 (bits : List Bool) :
    let z := appendBlocks 16 1 5 bits
    (Losing true 9 (16*z+3) (16*z+8) ∧ Losing true 9 (16*z+5) (16*z+10)) ↔
      bits.count true % 5 = 0 := by
  let z := appendBlocks 16 1 5 bits
  have hz : 5 ≤ z := seed_le_blocks (by decide : 0<16) 5 bits
  have h := blocks_mod 16 5 5 bits (by decide)
  change z % 5 = _ at h
  change (_ ∧ _) ↔ _
  rw [FixedRows.row9_mod5 z hz]
  omega

#print axioms game_mod15
#print axioms game_mod5
#print axioms game_mod5_at9
end PassNim.Counting
