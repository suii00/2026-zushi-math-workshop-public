import Four10Profile

namespace PassNim.Large
open PassNim

/-- For short suffixes the two bounded heads may be anywhere in input order. -/
def shortArm (h : Heaps) : TableArm :=
  if h.a < 1024 && h.b < 1024 then .ab else if h.a < 1024 then .ac else .bc

private theorem binaryDigits_bit (f : Nat → Bool) (n k : Nat) :
    (digits 2 (fun i => (f i).toNat) n).testBit k =
      if k < n then f (n-1-k) else false := by
  induction n generalizing k with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits]
    have small : (f n).toNat < 2 := by cases f n <;> decide
    have rule := Nat.testBit_two_pow_mul_add (digits 2 (fun i => (f i).toNat) n)
      (i := 1) (b := (f n).toNat) small k
    change (2 * digits 2 (fun i => (f i).toNat) n + (f n).toNat).testBit k = _ at rule
    rw [rule]
    cases k with
    | zero =>
      simp only [ite_true, Nat.zero_lt_succ, Nat.add_sub_cancel, Nat.sub_zero]
      cases f n <;> rfl
    | succ k =>
      rw [ite_eq_right (show ¬ k+1 < 1 by omega), show k+1-1 = k by omega, ih]
      simp [show k+1 < n+1 ↔ k < n by omega]
      rw [show n-1-k = n-(k+1) by omega]

theorem digit_bit {base r val k : Nat} :
    (digit base r val).testBit k = (decide (k < r) && decide (val = base+k)) := by
  apply Bool.eq_iff_iff.2
  unfold digit
  split <;> rename_i h
  · rw [Nat.testBit_two_pow]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · by_cases hk : k < r
    · have hv : val ≠ base+k := by intro eq; exact h (by omega)
      simp [hk, hv]
    · simp [hk]

def armReply (t : Certificate) (arm : TableArm) (h : Heaps) : Bool :=
  let q := toTable arm h
  t.value true q.a q.b == q.c

def armProfile (t : Certificate) (arm : TableArm) (h : Heaps) (d : Nat) : Nat :=
  let r := 2^d
  digits (2^r) (fun i =>
    digits 2 (fun k =>
      (armReply t arm (combine h d ⟨i/r, i%r, r-1-k⟩)).toNat) r) (r*r)

theorem armProfile_ab (t : Certificate) (h : Heaps) (d : Nat) :
    armProfile t .ab h d = short9Profile t h d := by
  simp only [armProfile, short9Profile, forceNat_eq]
  apply digits_congr
  intro i hi
  apply Nat.eq_of_testBit_eq
  intro k
  rw [binaryDigits_bit, digit_bit]
  by_cases hk : k < 2^d
  · apply Bool.eq_iff_iff.2
    simp [hk, armReply, combine, toTable, show 2^d-1-(2^d-1-k) = k by omega]
  · simp [hk]

private theorem armReply_answer {t : Certificate} (valid : Valid t 4096)
    (origin : t.value false 0 0 = 0) {m : Machine} (correct : Correct m)
    {n d : Nat} {arm : TableArm} {h lo : Heaps} (nonempty : 0 < n)
    (headFit : fits n h) (tailFit : fits d lo)
    (first : (toTable arm (combine h d lo)).a < 4096)
    (second : (toTable arm (combine h d lo)).b < 4096) :
    m.accept (m.run (encode n h ++ encode d lo)) ↔
      armReply t arm (combine h d lo) = true := by
  have wordNonempty : encode n h ≠ [] := by cases n with
    | zero => omega
    | succ n => simp [encode]
  have law := correct (encode n h ++ encode d lo) (by simp [wordNonempty])
  have decoded : decode (encode n h ++ encode d lo) = combine h d lo := by
    have zero : combine ⟨0, 0, 0⟩ n h = h := by cases h; simp [combine]
    unfold decode
    rw [List.foldl_append, read_encode _ _ _ headFit, zero, read_encode _ _ _ tailFit]
  rw [decoded] at law
  let heaps := combine h d lo
  have permute : Losing true heaps.a heaps.b heaps.c ↔
      Losing true (toTable arm heaps).a (toTable arm heaps).b (toTable arm heaps).c := by
    cases arm
    · rfl
    · exact losing_swap23 true heaps.a heaps.b heaps.c
    · exact losing_cycle true heaps.a heaps.b heaps.c
  exact law.trans (permute.trans ((completion_correct valid origin true _ _ _ first second).trans
    (by simp [armReply, heaps])))

private theorem bounded_combination {arm : TableArm} {h lo : Heaps}
    {d : Nat} (fit : fits d lo)
    (ha : (toTable arm h).a < 1024) (hb : (toTable arm h).b < 1024) (length : d ≤ 2) :
    (toTable arm (combine h d lo)).a < 4096 ∧ (toTable arm (combine h d lo)).b < 4096 := by
  have eq : toTable arm (combine h d lo) = combine (toTable arm h) d (toTable arm lo) := by
    cases arm <;> rfl
  have tails := toTable_fits (arm := arm) fit
  rw [eq]
  change _ < 4096 ∧ _ < 4096
  change (toTable arm lo).a < 2^d ∧ (toTable arm lo).b < 2^d ∧ _ at tails
  have limit : 2^d ≤ 4 := Nat.pow_le_pow_right (by decide) length
  have hcalc (x y : Nat) (hx : x < 1024) (hy : y < 2^d) : x*2^d+y < 4096 := by
    have ex := Nat.mul_le_mul_left x limit
    omega
  exact ⟨hcalc _ _ ha tails.1, hcalc _ _ hb tails.2.1⟩

theorem armProfile_of_same {t : Certificate} (valid : Valid t 4096)
    (origin : t.value false 0 0 = 0) {m : Machine} (correct : Correct m)
    {n₁ n₂ d : Nat} {arm₁ arm₂ : TableArm} {h₁ h₂ : Heaps}
    (n₁pos : 0 < n₁) (n₂pos : 0 < n₂)
    (fit₁ : fits n₁ h₁) (fit₂ : fits n₂ h₂)
    (a₁ : (toTable arm₁ h₁).a < 1024) (b₁ : (toTable arm₁ h₁).b < 1024)
    (a₂ : (toTable arm₂ h₂).a < 1024) (b₂ : (toTable arm₂ h₂).b < 1024)
    (length : d ≤ 2)
    (same : m.run (encode n₁ h₁) = m.run (encode n₂ h₂)) :
    armProfile t arm₁ h₁ d = armProfile t arm₂ h₂ d := by
  unfold armProfile
  apply digits_congr
  intro i hi
  apply digits_congr
  intro k hk
  let r := 2^d
  let lo : Heaps := ⟨i/r, i%r, r-1-k⟩
  have pos : 0 < r := Nat.two_pow_pos _
  have loFit : fits d lo :=
    ⟨(Nat.div_lt_iff_lt_mul pos).2 hi, Nat.mod_lt _ pos, by change r-1-k < r; omega⟩
  have l := bounded_combination loFit a₁ b₁ length
  have rightBound := bounded_combination loFit a₂ b₂ length
  have left := armReply_answer valid origin correct n₁pos fit₁ loFit l.1 l.2
  have right := armReply_answer valid origin correct n₂pos fit₂ loFit rightBound.1 rightBound.2
  have runEq : m.run (encode n₁ h₁ ++ encode d lo) = m.run (encode n₂ h₂ ++ encode d lo) := by
    simpa only [Machine.run, List.foldl_append] using
      congrArg (fun s => (encode d lo).foldl m.step s) same
  change (armReply t arm₁ (combine h₁ d lo)).toNat = (armReply t arm₂ (combine h₂ d lo)).toNat
  exact congrArg Bool.toNat (Bool.eq_iff_iff.2
    (left.symm.trans ((congrArg m.accept runEq).to_iff.trans right)))

def armKey (t : Certificate) (arm : TableArm) (h : Heaps) : Nat :=
  archiveRank (armProfile t arm h 0 + 2 * armProfile t arm h 1 + 512 * armProfile t arm h 2)

theorem armKey_ab (t : Certificate) (code : Nat) : armKey t .ab (head10 code) = short10Key t code := by
  simp only [armKey, short10Key, armProfile_ab]

theorem armKey_of_same {t : Certificate} (valid : Valid t 4096)
    (origin : t.value false 0 0 = 0) {m : Machine} (correct : Correct m)
    {n₁ n₂ : Nat} {arm₁ arm₂ : TableArm} {h₁ h₂ : Heaps}
    (n₁pos : 0 < n₁) (n₂pos : 0 < n₂)
    (fit₁ : fits n₁ h₁) (fit₂ : fits n₂ h₂)
    (a₁ : (toTable arm₁ h₁).a < 1024) (b₁ : (toTable arm₁ h₁).b < 1024)
    (a₂ : (toTable arm₂ h₂).a < 1024) (b₂ : (toTable arm₂ h₂).b < 1024)
    (same : m.run (encode n₁ h₁) = m.run (encode n₂ h₂)) :
    armKey t arm₁ h₁ = armKey t arm₂ h₂ := by
  have key {d : Nat} (hd : d ≤ 2) :=
    armProfile_of_same valid origin correct n₁pos n₂pos fit₁ fit₂ a₁ b₁ a₂ b₂ hd same
  simp only [armKey, key (d := 0) (by decide), key (d := 1) (by decide), key (d := 2) (by decide)]

#print axioms armKey_of_same
end PassNim.Large
