import Flags31
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.BinaryRec

namespace Gale

def packFlags : List Nat → Nat
  | [] => 0
  | v :: rest => Nat.bit (v == 1) (packFlags rest)

theorem packed_lookup (xs : List Nat) (i : Nat) :
    ((xs[i]?).getD 0 == 1) = (packFlags xs).testBit i := by
  induction xs generalizing i with
  | nil => simp [packFlags]
  | cons a rest ih =>
    cases i with
    | zero =>
      change (a == 1) = (Nat.bit (a == 1) (packFlags rest)).testBit 0
      exact (Nat.testBit_bit_zero _ _).symm
    | succ j => simpa [packFlags, Nat.testBit_bit_succ] using ih j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem packed_original : packFlags rowData31.toList = flagBits31 := by decide +kernel

theorem flags_match (i : Nat) : (rowData31.getD i 0 == 1) = flag31 i := by
  have h := packed_lookup rowData31.toList i
  rw [Array.getElem?_toList, packed_original] at h
  rw [Array.getD_eq_getD_getElem?]
  unfold flag31
  split
  · exact h
  · have size31 : rowData31.size = 5456 := by decide +kernel
    rw [Array.getElem?_eq_none (by omega)]
    rfl

#print axioms flags_match
end Gale
