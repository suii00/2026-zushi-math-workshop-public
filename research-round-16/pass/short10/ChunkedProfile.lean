import PackedTrue
import Short10Check

namespace PassNim.Large
open PassNim

theorem packed_field (row w b j : Nat) (hj : j < w) :
    field 13 (field (13*w) row b) j = field 13 row (w*b+j) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [field, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hk : k < 13
  · have hlt : 13*j+k < 13*w := by omega
    have heq : 13*w*b = 13*(w*b) := by rw [Nat.mul_assoc]
    rw [heq, Nat.mul_add]
    simp [hk, hlt, Nat.add_assoc]
  · simp [hk]

private theorem digits_append (base : Nat) (f : Nat → Nat) (m n : Nat) :
    digits base f (m+n) = base^n * digits base f m + digits base (fun i => f (m+i)) n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    rw [Nat.add_succ, digits, digits, ih, Nat.mul_add, Nat.add_assoc, Nat.pow_succ, Nat.mul_comm (base^n)]
    ac_rfl

private theorem digits_blocks (base w n : Nat) (f : Nat → Nat) :
    digits (base^w) (fun i => digits base (fun j => f (w*i+j)) w) n =
      digits base f (w*n) := by
  induction n with
  | zero => simp [digits]
  | succ n ih => rw [digits, ih, Nat.mul_succ, digits_append]

/-- Extract one contiguous chunk of each packed completion row, then read its individual values. -/
def chunkedProfile (h : Heaps) (d : Nat) : Nat :=
  let w := 2^d
  forceNat (h.a*w) fun a =>
  forceNat h.b fun b =>
  forceNat (h.c*w) fun c =>
  digits ((2^w)^w) (fun i =>
    forceNat (field (13*w) (packedTrue (a+i)) b) fun pack =>
    digits (2^w) (fun j => digit c w (field 13 pack j)) w) w

theorem chunkedProfile_eq (h : Heaps) (d : Nat) :
    chunkedProfile h d = short9Profile projectedData h d := by
  unfold chunkedProfile short9Profile
  simp only [forceNat_eq]
  let w : Nat := 2^d
  have hw : 0 < w := Nat.two_pow_pos d
  change digits ((2^w)^w) (fun i =>
    digits (2^w) (fun j => digit (h.c*w) w (field 13 (field (13*w) (packedTrue (h.a*w+i)) h.b) j)) w) w =
      digits (2^w) (fun i => digit (h.c*w) w (projectedData.value true (h.a*w+i/w) (h.b*w+i%w))) (w*w)
  rw [← digits_blocks]
  apply digits_congr
  intro i _
  apply digits_congr
  intro j hj
  rw [packed_field _ _ _ _ hj, packedTrue_spec, Nat.mul_add_div hw, Nat.mul_add_mod,
    Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.add_zero, Nat.mul_comm w h.b]

def chunkedShort10Key (q : Nat) : Nat :=
  let h := head10 q
  archiveRank (short9Profile projectedData h 0 + 2 * chunkedProfile h 1 + 512 * chunkedProfile h 2)

theorem chunkedShort10Key_eq (q : Nat) : chunkedShort10Key q = short10Key projectedData q := by
  simp only [chunkedShort10Key, short10Key, chunkedProfile_eq]

def fasterShort10Check (entries : Nat → Nat) (count i : Nat) : Bool :=
  forceNat (entries i) fun entry =>
  forceNat (short10Code entry) fun code =>
  head10Fits 1024 code && (chunkedShort10Key code == short10Rank entry) &&
    (i+1 >= count || short10Rank entry < short10Rank (entries (i+1)))

theorem fasterShort10Check_eq (entries : Nat → Nat) (count : Nat) :
    fasterShort10Check entries count = short10Check projectedData entries count := by
  funext i
  simp only [fasterShort10Check, short10Check, chunkedShort10Key_eq]

end PassNim.Large
