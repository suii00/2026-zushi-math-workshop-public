import RowTile
import RowArray31

namespace Gale

def packRows : List Nat → Nat
  | [] => 0
  | a :: rest => a + 64 * packRows rest

def digit6 (packed i : Nat) : Nat := (packed >>> (6*i)) % 64

private theorem digit6_succ (a tail j : Nat) (ha : a < 64) :
    digit6 (a+64*tail) (j+1) = digit6 tail j := by
  unfold digit6
  rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (6*j) 6, Nat.shiftRight_add]
  have drop : (a+64*tail) >>> 6 = tail := by
    rw [Nat.shiftRight_eq_div_pow]
    change (a+64*tail)/64=tail
    omega
  rw [drop]

theorem digit6_lookup (xs : List Nat) (small : xs.all (· < 64) = true) (i : Nat) :
    (xs[i]?).getD 0 = digit6 (packRows xs) i := by
  induction xs generalizing i with
  | nil => simp [packRows,digit6]
  | cons a rest ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at small
    cases i with
    | zero => simp [packRows,digit6, Nat.mod_eq_of_lt small.1]
    | succ j => simpa [packRows,digit6_succ _ _ _ small.1] using ih small.2 j

end Gale
