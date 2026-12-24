import PeriodicRows

namespace PassNim.FixedRows.Blocks

/-- Packed blocks of 128 signed, biased bytes. -/
structure Row where
  start : Nat
  period : Nat
  packed : Nat → Nat

def Row.value (row : Row) (b : Nat) : Nat :=
  let pos := if b < row.start then b else row.start + (b-row.start) % row.period
  (b + (row.packed (pos / 128) >>> (8 * (pos % 128))) % 256) - 64

theorem Row.shift (row : Row) {b p : Nat} (hb : row.start ≤ b) (bias : 64 ≤ b)
    (hd : row.period ∣ p) : row.value (b+p) = row.value b+p := by
  obtain ⟨q, rfl⟩ := hd
  have eq : b+row.period*q-row.start = (b-row.start)+q*row.period := by
    rw [Nat.mul_comm q]; omega
  have eqmod : (b-row.start+q*row.period)%row.period = (b-row.start)%row.period := by simp
  unfold Row.value
  simp only [Nat.not_lt.mpr hb, show ¬ b+row.period*q < row.start by omega, ite_false,
    eq, eqmod]
  omega

theorem shifts {rows : Nat → Row} {a cut p : Nat} (bias : 64 ≤ cut)
    (h : (List.range (a+1)).all (fun i =>
      decide ((rows i).start ≤ cut) && decide ((rows i).period ∣ p)) = true)
    (i : Nat) (hi : i ≤ a) (b : Nat) (hb : cut ≤ b) :
    (rows i).value (b+p) = (rows i).value b+p := by
  have hh := List.all_eq_true.1 h i (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  exact (rows i).shift (Nat.le_trans hh.1 hb) (by omega) hh.2

end PassNim.FixedRows.Blocks
