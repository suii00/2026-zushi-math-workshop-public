import BlockGame37
import CountingProjection

namespace PassNim.FixedRows.Blocks

private theorem row35_progression {scale low high m seed phase : Nat}
    (m_pos : 0 < m)
    (initial : (row 35).start ≤ scale*seed+low) (bias : 64 ≤ scale*seed+low)
    (period : (row 35).period ∣ scale*m)
    (residues : ∀ j : Fin m,
      (f 35 (scale*(seed+j.val)+low) == scale*(seed+j.val)+high) = ((seed+j.val)%m == phase))
    (y : Nat) (hy : seed ≤ y) :
    Losing true 35 (scale*y+low) (scale*y+high) ↔ y%m = phase := by
  rw [game _ _ _ (by decide : 35 ≤ 37)]
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    by_cases h : y < seed+m
    · have r := residues ⟨y-seed, by omega⟩
      simp only [Nat.add_sub_of_le hy] at r
      simpa only [beq_iff_eq] using Bool.eq_iff_iff.mp r
    · let z := y-m
      have hz : seed ≤ z := by dsimp [z]; omega
      have step : y=z+m := by dsimp [z]; omega
      have lower : scale*seed+low ≤ scale*z+low :=
        Nat.add_le_add_right (Nat.mul_le_mul_left scale hz) low
      have rewrite (tail : Nat) : scale*(z+m)+tail = (scale*z+tail)+scale*m := by
        rw [Nat.mul_add]
        ac_rfl
      have translate := Row.shift (row 35) (initial.trans lower) (bias.trans lower) period
      change f 35 (scale*z+low+scale*m) = f 35 (scale*z+low)+scale*m at translate
      rw [step, rewrite low, rewrite high, translate]
      simpa using ih z (by omega) hz

theorem row35_mod9 (y : Nat) (hy : 13 ≤ y) :
    Losing true 35 (5120*y+1) (5120*y+19) ↔ y%9=4 := by
  apply row35_progression (by decide) (by decide) (by decide) (by decide) _ y hy
  decide +kernel

theorem row35_mod45 (y : Nat) (hy : 41 ≤ y) :
    Losing true 35 (2048*y+1010) (2048*y+1027) ↔ y%45=41 := by
  apply row35_progression (by decide) (by decide) (by decide) (by decide) _ y hy
  decide +kernel

end PassNim.FixedRows.Blocks

namespace PassNim.Counting

/-- Each input bit contributes a six-bit block of value 0 or 5. -/
def high9 (bits : List Bool) := appendBlocks 64 5 65 bits

theorem game_mod9 (bits : List Bool) :
    Losing true 35 (1024*high9 bits+1) (1024*high9 bits+19) ↔ bits.count true % 9 = 0 := by
  let y := appendBlocks 64 1 13 bits
  have hy : 13 ≤ y := seed_le_blocks (by decide : 0<64) 13 bits
  have hz : high9 bits = 5*y := scale_blocks 64 5 13 bits
  rw [hz, show 1024*(5*y)=5120*y by omega, FixedRows.Blocks.row35_mod9 y hy]
  have weight := blocks_mod 64 9 13 bits (by decide)
  change y % 9 = _ at weight
  omega

/-- Each input bit contributes a twelve-bit block of value 0 or 1. -/
def high45 (bits : List Bool) := appendBlocks 4096 1 41 bits

theorem game_mod45 (bits : List Bool) :
    Losing true 35 (2048*high45 bits+1010) (2048*high45 bits+1027) ↔ bits.count true % 45 = 0 := by
  have hy : 41 ≤ high45 bits := seed_le_blocks (by decide : 0<4096) 41 bits
  rw [FixedRows.Blocks.row35_mod45 (high45 bits) hy]
  have weight := blocks_mod 4096 45 41 bits (by decide)
  change high45 bits % 45 = _ at weight
  omega

#print axioms game_mod9
#print axioms game_mod45
end PassNim.Counting
