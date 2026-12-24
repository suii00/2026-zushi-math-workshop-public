import LargeRanking
namespace PassNim.Large
open PassNim

theorem interval {f : Nat → Bool} (start length : Nat)
    (h : (List.range' start length).all f = true) : Checked f start (start+length) := by
  intro i hl hh
  exact List.all_eq_true.1 h i (List.mem_range'_1.mpr ⟨hl,hh⟩)

def both (t : Certificate) (a b : Nat) := localCheck t false a b && localCheck t true a b

theorem row_of_intervals (t : Certificate) (a n : Nat) (h : Checked (both t a) 0 n) :
    rowCheck t n a = true := by
  apply List.all_eq_true.2
  intro b hb
  exact h b (Nat.zero_le _) (List.mem_range.1 hb)

def forceNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n / 1 with
  | 0 => f 0
  | i+1 => f (i+1)

theorem forceNat_eq {α : Type} (n : Nat) (f : Nat → α) : forceNat n f = f n := by
  simp [forceNat]
  cases n <;> rfl

def fastProfile (t : Certificate) (q d : Nat) :=
  let r := 2^d
  let p := wordHead q
  forceNat (p.a*r) fun a =>
  forceNat (p.b*r) fun b =>
  forceNat (p.c*r) fun c =>
  digits (2^r) (fun i => digit c r (t.value true (a+i/r) (b+i%r))) (r*r)

def fastRecord (t : Certificate) (w : Family) (count i : Nat) : Bool :=
  forceNat (w.code i) fun c =>
  forceNat (w.short i) fun m =>
  prefixFits 256 c && ((fastProfile t c 0 + 2*fastProfile t c 1 + 512*fastProfile t c 2) == m) &&
    (if w.split m then prefixFits 128 c && (fastProfile t c 3 == w.long i) else w.long i == 0) &&
    (i+1 >= count || w.rank i < w.rank (i+1))

theorem fastProfile_eq (t : Certificate) (q d : Nat) : fastProfile t q d = profile t q d := by
  simp [fastProfile,forceNat_eq,profile]
  rfl

theorem fastRecord_eq (t : Certificate) (w : Family) (count : Nat) :
    fastRecord t w count = recordCheck t w count := by
  funext i
  simp [fastRecord,forceNat_eq,fastProfile_eq,shortProfile,recordCheck]

end PassNim.Large
