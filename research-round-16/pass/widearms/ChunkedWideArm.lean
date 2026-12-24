import WideArmCheck
import ChunkedProfile

namespace PassNim.Large
open PassNim

private theorem field_digits (r : Nat) (f : Nat → Nat) (small : ∀ i, f i < 2^r) (n k : Nat) :
    field r (digits (2^r) f n) k = if k < n then f (n-1-k) else 0 := by
  induction n generalizing k with
  | zero => simp [digits, field]
  | succ n ih =>
    rw [digits]
    cases k with
    | zero =>
      simp [field, Nat.mod_eq_of_lt (small n)]
    | succ k =>
      change (((2^r * digits (2^r) f n + f n) >>> (r*(k+1))) % (2^r)) = _
      rw [show r*(k+1) = r+r*k by simp [Nat.mul_add, Nat.add_comm], Nat.shiftRight_add]
      have shift : (2^r * digits (2^r) f n + f n) >>> r = digits (2^r) f n := by
        rw [Nat.shiftRight_eq_div_pow, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (small n), Nat.add_zero]
      rw [shift]
      change field r (digits (2^r) f n) k = _
      rw [ih]
      simp [show k+1 < n+1 ↔ k < n by omega, Nat.sub_sub, Nat.add_comm]

private theorem digit_lt_pow (r start x : Nat) : digit start r x < 2^r := by
  unfold digit
  split <;> rename_i h
  · exact Nat.pow_lt_pow_right (by decide) (by omega)
  · exact Nat.two_pow_pos _

private def pickReply (key r : Nat) (lo : Heaps) : Bool :=
  (field r key (r*r-1-(lo.a*r+lo.b))).testBit lo.c

private theorem picked_reply {t : Certificate} {h lo : Heaps} {d : Nat}
    (loFit : fits d lo) :
    pickReply (short9Profile t h d) (2^d) lo = armReply t .ab (combine h d lo) := by
  let r := 2^d
  have pos : 0 < r := Nat.two_pow_pos _
  change lo.a < r ∧ lo.b < r ∧ lo.c < r at loFit
  have lowPair : lo.a*r+lo.b < r*r := by
    have mul := Nat.mul_le_mul_right r (show lo.a+1 ≤ r by omega)
    rw [Nat.add_mul, Nat.one_mul] at mul
    omega
  simp only [short9Profile, forceNat_eq, pickReply]
  rw [field_digits _ _ (fun i => digit_lt_pow _ _ _)]
  change (if r*r-1-(lo.a*r+lo.b) < r*r then
      digit (h.c*r) r (t.value true (h.a*r+(r*r-1-(r*r-1-(lo.a*r+lo.b)))/r)
        (h.b*r+(r*r-1-(r*r-1-(lo.a*r+lo.b)))%r)) else 0).testBit lo.c = _
  rw [ite_eq_left (by omega), show r*r-1-(r*r-1-(lo.a*r+lo.b)) = lo.a*r+lo.b by omega]
  rw [Nat.mul_comm lo.a r, Nat.mul_add_div pos, Nat.mul_add_mod,
    Nat.div_eq_of_lt loFit.2.1, Nat.mod_eq_of_lt loFit.2.1, Nat.add_zero, digit_bit]
  apply Bool.eq_iff_iff.2
  simp [loFit.2.2, armReply, toTable, combine, r]

/-- Read the permuted short profile once, then restore the input-order bit positions. -/
private def chunkedArmProfile (arm : TableArm) (h : Heaps) (d : Nat) : Nat :=
  let r := 2^d
  forceNat (chunkedProfile (toTable arm h) d) fun key =>
  digits (2^r) (fun i => digits 2 (fun k =>
    (pickReply key r (toTable arm ⟨i/r, i%r, r-1-k⟩)).toNat) r) (r*r)

private theorem chunkedArmProfile_eq (arm : TableArm) (h : Heaps) (d : Nat) :
    chunkedArmProfile arm h d = armProfile projectedData arm h d := by
  simp only [chunkedArmProfile, forceNat_eq, chunkedProfile_eq, armProfile]
  apply digits_congr
  intro i hi
  apply digits_congr
  intro k hk
  let r := 2^d
  let lo : Heaps := ⟨i/r, i%r, r-1-k⟩
  have pos : 0 < r := Nat.two_pow_pos _
  have lf : fits d lo := ⟨(Nat.div_lt_iff_lt_mul pos).2 hi, Nat.mod_lt _ pos, by change r-1-k < r; omega⟩
  change (pickReply (short9Profile projectedData (toTable arm h) d) r (toTable arm lo)).toNat = _
  rw [picked_reply (toTable_fits lf)]
  cases arm <;> rfl

private def chunkedArmKey (h : Heaps) : Nat :=
  let arm := shortArm h
  archiveRank (chunkedArmProfile arm h 0 + 2*chunkedArmProfile arm h 1 + 512*chunkedArmProfile arm h 2)

def fasterWideArmCheck (base : Nat → Nat) (baseCount : Nat)
    (entries : Nat → Nat) (total i : Nat) : Bool :=
  forceNat (entries i) fun entry =>
  let h := head11 (armRecordCode entry)
  let k := armRecordRank entry
  let cut := armRecordCut entry
  wideFits h && chunkedArmKey h == k && cut ≤ baseCount &&
    (cut == 0 || short10Rank (base (cut-1)) < k) &&
    (cut == baseCount || k < short10Rank (base cut)) &&
    (i+1 >= total || k < armRecordRank (entries (i+1)))

theorem fasterWideArmCheck_eq (base : Nat → Nat) (baseCount : Nat)
    (entries : Nat → Nat) (total : Nat) :
    fasterWideArmCheck base baseCount entries total = wideArmCheck projectedData base baseCount entries total := by
  funext i
  simp only [fasterWideArmCheck, wideArmCheck, chunkedArmKey, armKey, chunkedArmProfile_eq]

end PassNim.Large
