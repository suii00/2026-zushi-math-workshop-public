import Std

/-! An explicit bound for binary words without an abelian cube of period ≥ 3.
A natural number packs the word: bit i is the letter at zero-based position i.
Only positions below the stated length are part of the word. -/
namespace Cube

def ones (w s : Nat) : Nat → Nat
  | 0 => 0
  | p+1 => ones w s p + if w.testBit (p+s) then 1 else 0

def CubeAt (w s p : Nat) : Prop :=
  ones w s p = ones w (s+p) p ∧ ones w (s+p) p = ones w (s+2*p) p

def Avoids (w n : Nat) : Prop :=
  ∀ s p, 3 ≤ p → s + 3*p ≤ n → ¬ CubeAt w s p

/-- Eight bit planes simultaneously count letters modulo 256 at all starts.
The proof uses only the forward implication: equal counts have equal encodings. -/
def bump : List Nat → Nat → List Nat
  | [], _ => []
  | x :: xs, carry => (x ^^^ carry) :: bump xs (x &&& carry)

def bumpBits : List Bool → Bool → List Bool
  | [], _ => []
  | x :: xs, carry => (x ^^ carry) :: bumpBits xs (x && carry)

def readAt (xs : List Nat) (s : Nat) := xs.map (fun x => x.testBit s)

theorem read_bump (xs : List Nat) (c s : Nat) :
    readAt (bump xs c) s = bumpBits (readAt xs s) (c.testBit s) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    simp only [bump, readAt, List.map_cons, Nat.testBit_xor, bumpBits, List.cons.injEq, true_and]
    simpa only [readAt, Nat.testBit_and] using ih (x &&& c)

theorem bumpBits_false (xs : List Bool) : bumpBits xs false = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [bumpBits, ih]

def sig : Nat → List Bool
  | 0 => List.replicate 8 false
  | k+1 => bumpBits (sig k) true

def planes (w : Nat) : Nat → List Nat
  | 0 => List.replicate 8 0
  | p+1 => bump (planes w p) (w >>> p)

theorem reads_counts (w s p : Nat) : readAt (planes w p) s = sig (ones w s p) := by
  induction p with
  | zero => simp [planes, readAt, ones, sig]
  | succ p ih =>
    rw [planes, read_bump, ih, Nat.testBit_shiftRight, ones]
    cases h : w.testBit (p+s) <;> simp [sig, bumpBits_false]

/-- Bit s is set if either of the two adjacent block comparisons differs. -/
def differences (p : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (x ^^^ (x >>> p)) ||| (x ^^^ (x >>> (2*p))) ||| differences p xs

theorem equal_reads (xs : List Nat) (s p : Nat)
    (h₁ : readAt xs s = readAt xs (s+p)) (h₂ : readAt xs s = readAt xs (s+2*p)) :
    (differences p xs).testBit s = false := by
  induction xs with
  | nil => simp [differences]
  | cons x xs ih =>
    have a := List.cons.inj h₁
    have b := List.cons.inj h₂
    have ha : x.testBit s = x.testBit (s+p) := a.1
    have hb : x.testBit s = x.testBit (s+2*p) := b.1
    have tail := ih a.2 b.2
    simp only [differences, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftRight, tail]
    rw [Nat.add_comm p s, Nat.add_comm (2*p) s, ← ha, ← hb]
    cases x.testBit s <;> rfl

def good (n p : Nat) (xs : List Nat) : Bool :=
  let mask := 2^(n-3*p+1)-1
  (mask &&& differences p xs) == mask

theorem good_sound {w n s p : Nat} (bound : s+3*p ≤ n)
    (check : good n p (planes w p) = true) : ¬ CubeAt w s p := by
  intro ⟨ha, hb⟩
  have h₁ : readAt (planes w p) s = readAt (planes w p) (s+p) := by simp only [reads_counts, ha]
  have h₂ : readAt (planes w p) s = readAt (planes w p) (s+2*p) := by simp only [reads_counts, ha, hb]
  have fail := equal_reads _ _ _ h₁ h₂
  simp only [good, beq_iff_eq] at check
  have h := congrArg (fun x : Nat => x.testBit s) check
  have inside : s < n-3*p+1 := by omega
  simp [Nat.testBit_and, Nat.testBit_two_pow_sub_one, inside, fail] at h

def scan (w n : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | k+1, p, xs => good n p xs && scan w n k (p+1) (bump xs (w >>> p))

theorem scan_sound {w n : Nat} (k p : Nat)
    (check : scan w n k p (planes w p) = true)
    (q : Nat) (lo : p ≤ q) (hi : q < p+k) : good n q (planes w q) = true := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    have h := Bool.and_eq_true_iff.mp check
    by_cases eq : q = p
    · simpa [eq] using h.1
    · exact ih (p+1) h.2 (by omega) (by omega)

theorem certificate {w n : Nat} (h : scan w n (n/3-2) 3 (planes w 3) = true) :
    Avoids w n := by
  intro s p hp hn
  exact good_sound hn (scan_sound _ _ h p hp (by omega))

end Cube
