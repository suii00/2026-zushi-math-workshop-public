import BlockGame37
import CountingProjection

namespace PassNim.FixedRows.Blocks

private theorem row_step (y : Nat) (hy : 456 ≤ y) :
    f 37 (1024*(y+225)+11) = f 37 (1024*y+11)+230400 := by
  rw [show 1024*(y+225)+11=1024*y+11+230400 by omega]
  apply Row.shift (row 37)
  · change 261199 ≤ 1024*y+11
    omega
  · omega
  · decide

private theorem residues (j : Fin 225) :
    (f 37 (1024*(456+j.val)+11) == 1024*(456+j.val)+29) = ((456+j.val)%225 == 6) := by
  revert j
  decide +kernel

theorem row37_mod225 (y : Nat) (hy : 456 ≤ y) :
    Losing true 37 (1024*y+11) (1024*y+29) ↔ y%225=6 := by
  rw [game _ _ _ (by decide : 37 ≤ 37)]
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    by_cases h : y < 681
    · have r := residues ⟨y-456, by omega⟩
      simp only [Nat.add_sub_of_le hy] at r
      simpa only [beq_iff_eq] using Bool.eq_iff_iff.mp r
    · let z := y-225
      have hz : 456 ≤ z := by dsimp [z]; omega
      have e : y=z+225 := by dsimp [z]; omega
      have prev := ih z (by omega) hz
      rw [e, row_step z hz, show 1024*(z+225)+29=1024*z+29+230400 by omega]
      simpa using prev

end PassNim.FixedRows.Blocks

namespace PassNim.Counting

theorem game_mod225 (bits : List Bool) :
    Losing true 37 (64*high225 bits+11) (64*high225 bits+29) ↔ bits.count true % 225 = 0 :=
  projection225 (Losing true) FixedRows.Blocks.row37_mod225 bits

#print axioms game_mod225
end PassNim.Counting
