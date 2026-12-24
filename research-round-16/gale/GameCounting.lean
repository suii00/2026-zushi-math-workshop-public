import CertifiedHeads
import CountingProjection

namespace Gale.FixedHeads.Exact

private theorem tail (z : Nat) (hz : 6 ≤ z) :
    value 6 7 (8*z+2) = 8*z+7 ↔ z%3 = 0 := by
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    by_cases h : z < 12
    · interval_cases z <;> decide +kernel
    · let y := z-6
      have hy : 6 ≤ y := by dsimp [y]; omega
      have eq : z = y+6 := by dsimp [y]; omega
      have step : value 6 7 (8*y+2+48) = value 6 7 (8*y+2)+48 :=
        stored_shift _ 44 48 6 7 (8*y+2) (by decide) (by omega)
      have prev := ih y (by omega) hy
      rw [show 8*z+2=8*y+2+48 by omega, step]
      omega

/-- Divisibility of the number of true bits by three reduces to one
    canonically sorted position with four different piles larger than two. -/
theorem game_mod3 (bits : List Bool) :
    let z := PassNim.Counting.appendBlocks 4 1 6 bits
    Losing ⟨6,7,8*z+2,8*z+7⟩ ↔ bits.count true % 3 = 0 := by
  let z := PassNim.Counting.appendBlocks 4 1 6 bits
  have hz : 6 ≤ z := PassNim.Counting.seed_le_blocks (by decide : 0 < 4) 6 bits
  have h := (all_heights ⟨6,7,8*z+2,8*z+7⟩ (by decide : 6 ≤ 7) (by decide : 7 ≤ 7)).symm
  have q := PassNim.Counting.blocks_mod 4 3 6 bits (by decide)
  change z % 3 = _ at q
  change Losing ⟨6,7,8*z+2,8*z+7⟩ ↔ _
  rw [h]
  simp only [marked, show ¬6+7=0 by decide, ite_false, beq_iff_eq]
  rw [eq_comm, tail z hz]
  omega

#print axioms game_mod3

end Gale.FixedHeads.Exact
