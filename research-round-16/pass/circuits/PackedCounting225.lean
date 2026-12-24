import GameCounting225

namespace PassNim.Counting

/-- Read the input starting with the bit assigned to the least significant
    data block. Each base-256 digit is zero or a constant times that one bit. -/
def pack225 (factor : Nat) : List Bool → Nat
  | [] => 675
  | bit :: rest =>
      256 * pack225 ((196 * factor) % 225) rest + if bit then factor % 225 else 0

private theorem inverse256 (factor : Nat) :
    256 * ((196 * factor) % 225) ≡ factor [MOD 225] := by
  calc
    256 * ((196 * factor) % 225) ≡ 256 * (196 * factor) [MOD 225] :=
      (Nat.mod_modEq _ _).mul_left _
    _ = (256 * 196) * factor := by ring
    _ ≡ 1 * factor [MOD 225] := (by decide : 256*196 ≡ 1 [MOD 225]).mul_right _
    _ = factor := by simp

theorem pack225_mod (factor : Nat) (bits : List Bool) :
    pack225 factor bits ≡ factor * bits.count true [MOD 225] := by
  induction bits generalizing factor with
  | nil => simp [pack225]; decide
  | cons b rest ih =>
    have step : 256 * pack225 ((196 * factor) % 225) rest ≡
        factor * rest.count true [MOD 225] := by
      calc
        _ ≡ 256 * (((196 * factor) % 225) * rest.count true) [MOD 225] :=
          (ih _).mul_left 256
        _ = (256 * ((196 * factor) % 225)) * rest.count true := by ring
        _ ≡ _ [MOD 225] := (inverse256 factor).mul_right _
    cases b
    · simpa [pack225, List.count_cons] using step
    · simpa [pack225, List.count_cons, Nat.mul_add, Nat.add_comm] using
        step.add (Nat.mod_modEq factor 225)

private theorem pack225_large (factor : Nat) (bits : List Bool) : 675 ≤ pack225 factor bits := by
  induction bits generalizing factor with
  | nil => rfl
  | cons _ rest ih =>
    change 675 ≤ 256 * pack225 ((196 * factor) % 225) rest + _
    have := ih ((196 * factor) % 225)
    omega

def packedY (factor : Nat) (bits : List Bool) := 256 * pack225 factor bits + 6

/-- The low fixed digit adds six. Every input bit occupies just eight binary
    positions in each of the two large heaps, at every input length. -/
theorem game_packed225 (factor : Nat) (bits : List Bool) :
    Losing true 37 (1024*packedY factor bits+11) (1024*packedY factor bits+29) ↔
      (factor * bits.count true) % 225 = 0 := by
  have large := pack225_large factor bits
  rw [FixedRows.Blocks.row37_mod225 _ (by unfold packedY; omega)]
  have h := pack225_mod factor bits
  change pack225 factor bits % 225 = _ at h
  unfold packedY
  omega

theorem game_packed_mod225 (bits : List Bool) :
    Losing true 37 (1024*packedY 1 bits+11) (1024*packedY 1 bits+29) ↔
      bits.count true % 225 = 0 := by simpa using game_packed225 1 bits

theorem game_packed_mod75 (bits : List Bool) :
    Losing true 37 (1024*packedY 3 bits+11) (1024*packedY 3 bits+29) ↔
      bits.count true % 75 = 0 := by rw [game_packed225]; omega

theorem game_packed_mod25 (bits : List Bool) :
    Losing true 37 (1024*packedY 9 bits+11) (1024*packedY 9 bits+29) ↔
      bits.count true % 25 = 0 := by rw [game_packed225]; omega

#print axioms game_packed225
#print axioms game_packed_mod225
#print axioms game_packed_mod75
#print axioms game_packed_mod25
end PassNim.Counting
