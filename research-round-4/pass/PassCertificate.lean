import PassGame

namespace PassNim

def rowCheck (t : Certificate) (n a : Nat) : Bool :=
  (List.range n).all fun b => localCheck t false a b && localCheck t true a b

def Checked (check : Nat → Bool) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → check i = true

theorem Checked.single {f : Nat → Bool} (i : Nat) (h : f i = true) :
    Checked f i (i+1) := by
  intro j hj hk
  have e : j=i := by omega
  exact e ▸ h

theorem Checked.combine {f : Nat → Bool} {lo mid hi : Nat}
    (left : Checked f lo mid) (right : Checked f mid hi) : Checked f lo hi := by
  intro i hlow hhigh
  by_cases h : i < mid
  · exact left i hlow h
  · exact right i (by omega) hhigh

theorem valid_of_checked {t : Certificate} {n : Nat}
    (h : Checked (rowCheck t n) 0 n) : Valid t n := by
  intro p a b ha hb
  have row := List.all_eq_true.1 (h a (Nat.zero_le _) ha) b (List.mem_range.2 hb)
  rw [Bool.and_eq_true] at row
  cases p
  · exact row.1
  · exact row.2

/-- Each row stores its used-bitset at indices divisible by eight. -/
def advance (f : Nat → Nat) (start acc : Nat) : Nat → Nat
  | 0 => acc
  | r+1 => advance f start acc r ||| (2 ^ f (start+r))

def field (bits pack index : Nat) := (pack >>> (bits*index)) % (2^bits)

def ofPacked (values : Nat → Nat) (checkpoints : Bool → Nat → Nat)
    (valueBits maskBits : Nat) : Certificate :=
  let f := fun (p : Bool) (a b : Nat) =>
    if p then field valueBits (values a) b else a ^^^ b
  ⟨f, fun p a b => let chunk := b/8
                    let base := field maskBits (checkpoints p a) chunk
                    advance (f p a) (8*chunk) base (b%8)⟩

end PassNim
